use crate::{literal_id, programs::xmss_dsl::circuit::{self as components, REGISTRY}};
use super::circuit as c;
use super::{Claim, XmssProgram};
use crate::verifier::{Header, pack_frames};
use crate::{Error, Result, Statement};
use lean_xmss_legacy::{LeanXmssSignature, internals as native};

type Digest = [u64; 2];
type State = [u64; 25];

fn words<const N: usize>(bytes: &[u8]) -> [u64; N] {
    let (chunks, tail) = bytes.as_chunks::<8>();
    assert!(tail.is_empty());
    let chunks: &[[u8; 8]; N] = chunks.try_into().unwrap();
    chunks.map(u64::from_le_bytes)
}

fn permute(mut state: State) -> State {
    tracing::info_span!("Keccak evaluation").in_scope(|| keccak256::keccak_f(&mut state));
    state
}

fn short_input(pp: Digest, header: u64, payload: [u64; 6]) -> State {
    let mut input = [0; 25];
    input[..2].copy_from_slice(&pp);
    input[2] = (header & ((1 << 37) - 1)) | (((header >> 37) & 0xff) << 55);
    input[4..10].copy_from_slice(&payload);
    input[6] ^= (header >> 45) & 0x3f;
    input[10] = (header >> 51) & 1;
    input[16] = 1 << 63;
    input
}

#[derive(Clone, Copy)]
struct Tree {
    pp: Digest,
    layer: u64,
    epoch: u32,
}

impl Tree {
    fn context(self) -> u64 {
        u64::from(self.epoch) | (self.layer << 32)
    }

    fn header(self, index: u32, kind: u8) -> u64 {
        u64::from(index) | (self.layer << 37) | (u64::from(kind) << 38)
    }

    fn leaf_address(self) -> u64 {
        u64::from(self.epoch) | (self.layer << 55) | (u64::from(native::TWEAK_LEAF) << 56)
    }

    fn chain_context(self, ordinal: usize, position: usize) -> u64 {
        self.context() | (((ordinal & 63) as u64) << 33) | ((position as u64) << 39)
    }
}

struct Solver {
    frames: Vec<Vec<Vec<u64>>>,
}

impl Solver {
    fn new() -> Self {
        Self {
            frames: vec![Vec::new(); components::REGISTRY.len()],
        }
    }

    fn short(&mut self, pp: Digest, header: u64, payload: [u64; 6]) -> Digest {
        let input = short_input(pp, header, payload);
        let output = permute(input);
        self.frames[literal_id!(REGISTRY; components::sponge_short)].push([pp.as_slice(), &[header], &payload, &output].concat());
        self.frames[literal_id!(REGISTRY; components::keccak_f)].push([output, input].concat());
        [output[0], output[1]]
    }

    fn chain_end(&mut self, tree: Tree, ordinal: usize, end: Digest) {
        let context = tree.chain_context(ordinal, 3);
        self.frames[literal_id!(REGISTRY; components::chain_0) + 3].push([tree.pp.as_slice(), &[context], &end, &end].concat());
    }

    fn chain(&mut self, tree: Tree, ordinal: usize, from: usize, value: Digest) -> Digest {
        let base_header = tree.header(tree.epoch, native::TWEAK_CHAIN) | ((ordinal as u64) << 45);
        let header = |position: usize| base_header | ((position as u64) << 43);
        let mut route = [[0; 2]; 4];
        route[from] = value;
        for position in from..3 {
            let [lo, hi] = route[position];
            route[position + 1] = self.short(tree.pp, header(position), [lo, hi, 0, 0, 1, 0]);
        }
        let end = route[3];
        for position in from..3 {
            let context = tree.chain_context(ordinal, position);
            let next_context = tree.chain_context(ordinal, position + 1);
            self.frames[literal_id!(REGISTRY; components::chain_0) + position].push(
                [
                    tree.pp.as_slice(),
                    &[context],
                    &route[position],
                    &end,
                    &route[position + 1],
                    &[header(position), next_context],
                ]
                .concat(),
            );
        }
        self.chain_end(tree, ordinal, end);
        end
    }

    fn leaf_sponge(&mut self, tree: Tree, token: u64, ends: &[Digest; 58]) -> State {
        // P | leaf address | 58 endpoints, followed by Keccak's pad10*1.
        let mut blocks = [[0; 17]; c::FORMATTERS.len()];
        let padded = blocks.as_flattened_mut();
        let end = 4 + ends.as_flattened().len();
        padded[..2].copy_from_slice(&tree.pp);
        padded[2] = tree.leaf_address();
        padded[4..end].copy_from_slice(ends.as_flattened());
        padded[end] = 1;
        *padded.last_mut().unwrap() |= 1 << 63;
        let mut state = [0; 25];
        for (block, rate) in blocks.iter().enumerate() {
            let token = token + block as u64;
            let return_to = c::sponge_return(block) as u64;
            let mut input = state;
            for (lane, &word) in input.iter_mut().zip(rate) {
                *lane ^= word;
            }
            let output = permute(input);
            self.frames[literal_id!(REGISTRY; components::sponge_full)]
                .push([&[return_to, token, token + 1][..], &state, rate, &output].concat());
            self.frames[literal_id!(REGISTRY; components::keccak_f)].push([output, input].concat());
            state = output;
        }
        state
    }

    fn wots_blocks(
        &mut self,
        tree: Tree,
        token: u64,
        mut remaining: u128,
        values: &[Digest; 58],
        ends: &[Digest; 58],
        state: State,
    ) {
        let mut checksum = 0u8;
        let mut pending = 0;
        let leaf = &state[..2];
        for (block, &formatter) in c::FORMATTERS.iter().enumerate() {
            let token = token + block as u64;
            let start = c::CHAIN_STARTS[block];
            let count = c::CHAIN_COUNTS[block];
            let mut block_values = [[0; 2]; 9];
            let mut block_ends = [[0; 2]; 9];
            block_values[..count].copy_from_slice(&values[start..start + count]);
            block_ends[..count].copy_from_slice(&ends[start..start + count]);
            let return_to = c::sponge_return(block) as u64;
            let mut format_frame = [
                &[token, token + 1, return_to][..],
                &tree.pp,
                &[tree.context(), pending],
                block_ends.as_flattened(),
            ]
            .concat();
            if formatter == literal_id!(REGISTRY; components::leaf_first) {
                format_frame.push(tree.leaf_address());
            }
            self.frames[formatter].push(format_frame);

            let control = [
                token,
                tree.pp[0],
                tree.pp[1],
                tree.context(),
                remaining as u64,
                (remaining >> 64) as u64,
                u64::from(checksum),
                pending,
            ];
            let digits = remaining as u64 & ((1 << (2 * count)) - 1);
            let mut prefixes = [0; 8];
            let mut calls = [[0; 2]; 9];
            for (slot, call) in calls.iter_mut().enumerate() {
                let digit = ((digits >> (2 * slot)) & 3) as u8;
                checksum += digit;
                if let Some(prefix) = prefixes.get_mut(slot) {
                    *prefix = checksum;
                }
                let position = if slot < count { usize::from(digit) } else { 3 };
                *call = [
                    tree.chain_context(start + slot, position),
                    (literal_id!(REGISTRY; components::chain_0) + position) as u64,
                ];
            }
            let checksums = [
                (1 << block) | (digits << 8),
                u64::from_le_bytes(prefixes),
                u64::from(checksum),
            ];
            remaining >>= 2 * count;
            pending = match formatter {
                id if id == literal_id!(REGISTRY; components::leaf_first) => block_ends[6][1],
                id if id == literal_id!(REGISTRY; components::leaf_plain) => block_ends[8][1],
                _ => 0,
            };
            let next = c::block_successor(block) as u64;
            let outputs = [
                remaining as u64,
                (remaining >> 64) as u64,
                pending,
                token + 1,
                next,
                formatter as u64,
                return_to,
            ];
            self.frames[literal_id!(REGISTRY; components::wots_block)].push(
                [
                    control.as_slice(),
                    leaf,
                    block_values.as_flattened(),
                    block_ends.as_flattened(),
                    &checksums,
                    calls.as_flattened(),
                    &outputs,
                ]
                .concat(),
            );
        }
        self.frames[literal_id!(REGISTRY; components::wots_done)].push(
            [
                &[
                    token + 8,
                    tree.pp[0],
                    tree.pp[1],
                    tree.context(),
                    remaining as u64,
                    (remaining >> 64) as u64,
                    u64::from(checksum),
                    pending,
                ][..],
                leaf,
                &state,
            ]
            .concat(),
        );
    }

    fn wots(
        &mut self,
        address: usize,
        tree: Tree,
        message: [u64; 4],
        signature: &native::LayerSignature,
    ) -> Digest {
        let token = (address as u64) << 5 | tree.layer << 4;
        let randomizer: Digest = words(signature.randomizer());
        let header =
            tree.header(tree.epoch, native::TWEAK_MSG) | (u64::from(tree.layer == 0) << 51);
        let low = [message[2], message[3], randomizer[0], randomizer[1]];
        let high = [randomizer[0], randomizer[1], 1, 0];
        let lanes = if tree.layer == 0 { low } else { high };
        let first_perm = self.frames[literal_id!(REGISTRY; components::keccak_f)].len();
        let encoded = self.short(
            tree.pp,
            header,
            [
                message[0], message[1], lanes[0], lanes[1], lanes[2], lanes[3],
            ],
        );
        let digits = u128::from(encoded[0]) | (u128::from(encoded[1]) << 64);
        // Unused controller slots call the terminal chain with equal zero values.
        for (&start, &count) in c::CHAIN_STARTS.iter().zip(&c::CHAIN_COUNTS) {
            for slot in count..9 {
                self.chain_end(tree, start + slot, [0; 2]);
            }
        }
        let values = signature.chain_values().map(|bytes| words(&bytes));
        let ends = std::array::from_fn(|i| {
            self.chain(tree, i, ((digits >> (2 * i)) & 3) as usize, values[i])
        });
        let state = self.leaf_sponge(tree, token, &ends);
        // Preserve instance order: the eight leaf permutations precede the short
        // hashes in the committed column. Only Vec handles move here.
        self.frames[literal_id!(REGISTRY; components::keccak_f)][first_perm..].rotate_right(c::FORMATTERS.len());
        self.wots_blocks(tree, token, digits, &values, &ends, state);
        let leaf = [state[0], state[1]];
        let selects: [[u64; 2]; 4] = std::array::from_fn(|i| [low[i] ^ lanes[i], lanes[i]]);
        self.frames[literal_id!(REGISTRY; components::wots)].push(
            [
                &[address as u64][..],
                &tree.pp,
                &[tree.context()],
                &message,
                &leaf,
                &randomizer,
                &encoded,
                &[header],
                selects.as_flattened(),
                &[token],
            ]
            .concat(),
        );
        leaf
    }

    fn path(
        &mut self,
        tree: Tree,
        mut value: Digest,
        siblings: &[[u8; 16]; 16],
        expected: Option<Digest>,
    ) -> Digest {
        let first_step = self.frames[literal_id!(REGISTRY; components::path)].len();
        let mut index = tree.epoch;
        for (level, sibling) in siblings.iter().enumerate() {
            let sibling: Digest = words(sibling);
            let (left, right) = if index & 1 == 0 {
                (value, sibling)
            } else {
                (sibling, value)
            };
            let level = level as u64;
            let context = u64::from(index) | (tree.layer << 32) | (level << 33);
            index >>= 1;
            let next_context = u64::from(index) | (tree.layer << 32) | ((level + 1) << 33);
            let header = tree.header(index, native::TWEAK_NODE) | ((level + 1) << 32);
            let next = self.short(
                tree.pp,
                header,
                [left[0], left[1], right[0], right[1], 1, 0],
            );
            let target = if level == 15 { literal_id!(REGISTRY; components::path_done) } else { literal_id!(REGISTRY; components::path) };
            // The circuit stores the shared swap mask for each pair of lanes
            // and the three nontrivial carries of the four-bit level increment.
            let carries = (level & !(level + 1)) >> 1;
            let swap: [[u64; 3]; 2] =
                std::array::from_fn(|i| [value[i] ^ left[i], left[i], right[i]]);
            self.frames[literal_id!(REGISTRY; components::path)].push(
                [
                    tree.pp.as_slice(),
                    &[context],
                    &value,
                    &[0; 2],
                    &sibling,
                    swap.as_flattened(),
                    &[carries, next_context],
                    &next,
                    &[header, target as u64],
                ]
                .concat(),
            );
            value = next;
        }
        let root = expected.unwrap_or(value);
        for frame in &mut self.frames[literal_id!(REGISTRY; components::path)][first_step..] {
            frame[5..7].copy_from_slice(&root);
        }
        let context = u64::from(index) | (tree.layer << 32) | (16 << 33);
        self.frames[literal_id!(REGISTRY; components::path_done)].push([tree.pp.as_slice(), &[context], &value, &root].concat());
        value
    }

    fn verify(&mut self, address: usize, claim: &Claim, signature: &LeanXmssSignature) {
        let key: [u64; 4] = words(&claim.public_key);
        let message = words(&claim.message);
        let index = signature.leaf_index();
        let bottom = Tree {
            pp: [key[2], key[3]],
            layer: 0,
            epoch: index,
        };
        let top = Tree {
            layer: 1,
            epoch: index >> 16,
            ..bottom
        };
        let bottom_sig = native::sig_bottom(signature);
        let top_sig = native::sig_top(signature);
        let bottom_leaf = self.wots(address, bottom, message, bottom_sig);
        let bottom_root = self.path(bottom, bottom_leaf, bottom_sig.path(), None);
        let top_leaf = self.wots(
            address,
            top,
            [bottom_root[0], bottom_root[1], 0, 0],
            top_sig,
        );
        self.path(top, top_leaf, top_sig.path(), Some([key[0], key[1]]));
        self.frames[literal_id!(REGISTRY; components::verify)].push(
            [
                &[address as u64][..],
                &key,
                &message,
                &[u64::from(index)],
                &bottom_leaf,
                &bottom_root,
                &top_leaf,
                &[top.context()],
            ]
            .concat(),
        );
    }
}

// The batch adder stores its 32-bit result and the carry out of each bit.
fn increment_frame(value: u32) -> u64 {
    let next = value + 1;
    u64::from(next) | (u64::from(value & !next) << 32)
}

impl XmssProgram {
    /// Signatures are prover witnesses; only the claims become read-once public cells.
    /// Invalid signatures may produce an execution, whose proof must fail verification.
    pub fn solve(
        &self,
        claims: &[Claim],
        signatures: &[LeanXmssSignature],
    ) -> Result<(Statement, Header, Vec<u64>)> {
        let (statement, frames) = self.solve_frames(claims, signatures)?;
        let (header, words) = pack_frames(self.verifier.program(), &frames, vec![])?;
        Ok((statement, header, words))
    }

    /// Generate per-component frames in signature order, before witness packing.
    pub fn solve_frames(
        &self,
        claims: &[Claim],
        signatures: &[LeanXmssSignature],
    ) -> Result<(Statement, Vec<Vec<Vec<u64>>>)> {
        let _span = tracing::info_span!("Solve XMSS").entered();
        let total = claims.len();
        if total != signatures.len() || total > u32::MAX as usize {
            return Err(Error::Statement("XMSS batch shape"));
        }
        let mut solver = Solver::new();
        let root_target = if total == 0 { literal_id!(REGISTRY; components::batch_done) } else { literal_id!(REGISTRY; components::batch_next) };
        solver.frames[literal_id!(REGISTRY; components::entry)].push(vec![
            total as u64,
            u64::from(total == 0),
            root_target as u64,
        ]);
        solver.frames[literal_id!(REGISTRY; components::batch_done)].push(vec![total as u64, 0]);
        let dispatcher = tracing::dispatcher::get_default(Clone::clone);
        let mut batches = tracing::info_span!("XMSS signatures").in_scope(|| {
            parallel::map_collect(total, |address| {
                tracing::dispatcher::with_default(&dispatcher, || {
                    let mut solver = Solver::new();
                    let remaining = (total - address - 1) as u32;
                    let target = if remaining == 0 {
                        literal_id!(REGISTRY; components::batch_done)
                    } else {
                        literal_id!(REGISTRY; components::batch_next)
                    };
                    solver.frames[literal_id!(REGISTRY; components::batch_next)].push(vec![
                        address as u64,
                        u64::from(remaining) + 1,
                        u64::from(remaining),
                        increment_frame(remaining),
                        increment_frame(address as u32),
                        address as u64 + 1,
                        u64::from(remaining == 0),
                        target as u64,
                    ]);
                    solver.verify(address, &claims[address], &signatures[address]);
                    solver.frames
                })
            })
        });
        tracing::info_span!("XMSS merge").in_scope(|| {
            for (id, instances) in solver.frames.iter_mut().enumerate() {
                instances.reserve(batches.iter().map(|batch| batch[id].len()).sum());
                for batch in &mut batches {
                    instances.append(&mut batch[id]);
                }
            }
        });
        let counts = solver
            .frames
            .iter()
            .map(|rows| {
                u32::try_from(rows.len()).map_err(|_| Error::Statement("XMSS component count"))
            })
            .collect::<Result<_>>()?;
        let statement = Statement {
            counts,
            public_input: vec![total as u64],
            initial_ram: vec![],
            final_ram: vec![],
            read_once: claims.iter().map(Claim::words).collect(),
            log_inv_rate: 1,
        };
        Ok((statement, solver.frames))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::description::{AffineBit, WordSource};

    #[test]
    fn wots_block_binds_the_selected_tag_and_forwarded_words() {
        let tree = Tree {
            pp: [5, 7],
            layer: 1,
            epoch: 123,
        };
        let ends = std::array::from_fn(|i| [i as u64, !(i as u64)]);
        let mut solver = Solver::new();
        solver.wots_blocks(
            tree,
            16,
            0xbeef_dead_1029_febc_5a65_7890_7654_3210,
            &[[0; 2]; 58],
            &ends,
            [0; 25],
        );
        let program = super::super::program();
        let component = &program.components[literal_id!(REGISTRY; components::wots_block)];
        let rows = component.local_r1cs().unwrap();
        let satisfied = |frame: &[u64]| {
            let bit = |row: &AffineBit| {
                row.terms.iter().fold(row.constant, |v, &i| {
                    v ^ (frame[i as usize / 64] >> (i % 64) & 1 != 0)
                })
            };
            rows.left
                .iter()
                .zip(&rows.right)
                .zip(&rows.add)
                .all(|((a, b), c)| bit(a) & bit(b) == bit(c))
        };
        // Nine chain calls precede the control call. Its arguments 4..8
        // carry the shifted digest, outgoing checksum and pending sponge lane.
        let next_args = &component.left[9][3..];
        for (block, frame) in solver.frames[literal_id!(REGISTRY; components::wots_block)].iter_mut().enumerate() {
            for tag in 0..8 {
                frame[0] = 16 + tag;
                assert_eq!(satisfied(frame), tag as usize == block);
            }
            frame[0] = 16 + block as u64;
            for source in &next_args[4..8] {
                let WordSource::Witness(word) = *source else {
                    unreachable!()
                };
                for mask in [1, 1 << 63] {
                    frame[word as usize] ^= mask;
                    assert!(!satisfied(frame));
                    frame[word as usize] ^= mask;
                }
            }
        }
    }

    #[test]
    fn short_hash_lanes_match_the_affine_call_on_every_basis_bit() {
        let program = super::super::program();
        let port = &program.components[literal_id!(REGISTRY; components::sponge_short)].left[0][2..27];
        let check = |words: [u64; 9]| {
            let input = short_input(
                [words[0], words[1]],
                words[2],
                words[3..].try_into().unwrap(),
            );
            for (lane, source) in input.into_iter().zip(port) {
                assert_eq!(lane, source.evaluate(&words));
            }
        };
        check([0; 9]);
        for i in 0..9 * 64 {
            let mut words = [0; 9];
            words[i / 64] = 1 << (i % 64);
            check(words);
        }
    }
}
