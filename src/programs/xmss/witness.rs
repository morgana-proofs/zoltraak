use super::circuit::{self as c, Locals};
use super::{Claim, KECCAK_COMPONENTS, XmssProgram};
use crate::compiler::Word;
use crate::prover::{
    Execution,
    witness::{DenseWitness, GenericComponentProver},
};
use crate::{Error, Result, Statement};
use lean_xmss::{LeanXmssSignature, internals as native};

type Digest = [u8; 16];

fn words(bytes: &[u8]) -> Vec<u64> {
    bytes
        .as_chunks::<8>()
        .0
        .iter()
        .map(|b| u64::from_le_bytes(*b))
        .collect()
}
fn digest(state: &[u64]) -> Digest {
    let mut out = [0; 16];
    out[..8].copy_from_slice(&state[0].to_le_bytes());
    out[8..].copy_from_slice(&state[1].to_le_bytes());
    out
}
fn set(frame: &mut [u64], slots: &[Word], values: &[u64]) {
    assert_eq!(slots.len(), values.len());
    for (word, &value) in slots.iter().zip(values) {
        frame[word.0 as usize] = value;
    }
}

struct Solver<'a> {
    model: &'a XmssProgram,
    execution: Execution,
}
impl Solver<'_> {
    fn frame(&self, id: usize, args: &[u64]) -> Vec<u64> {
        match &self.model.functions[id].plan {
            Some(plan) => plan.allocate(args),
            None => args.to_vec(),
        }
    }
    fn add(&mut self, id: usize, mut frame: Vec<u64>) {
        if let Some(plan) = &self.model.functions[id].plan {
            plan.complete(&mut frame);
        }
        self.execution.spawn(id, DenseWitness::new(frame));
    }
    fn hash(&mut self, id: usize, args: Vec<u64>) {
        self.add(id, args);
    }

    fn wots(
        &mut self,
        pp: &Digest,
        layer: usize,
        e: u32,
        message: &[u8],
        signature: &native::LayerSignature,
    ) -> Digest {
        let id = c::WOTS + layer;
        let context = u64::from(e) | ((layer as u64) << 32);
        let encoded = tracing::info_span!("Keccak evaluation")
            .in_scope(|| native::message_digest(pp, layer, e, signature.randomizer(), message));
        let codeword = std::array::from_fn::<_, 58, _>(|i| (encoded[i / 4] >> (2 * (i % 4))) & 3);
        let mut routes = Vec::with_capacity(58);
        let mut ends = [[0; 16]; 58];
        for i in 0..58 {
            let from = codeword[i] as usize;
            let mut route = vec![signature.chain_values()[i]];
            for step in from..3 {
                route.push(
                    tracing::info_span!("Keccak evaluation").in_scope(|| {
                        native::chain(pp, layer, e, i, step, 1, *route.last().unwrap())
                    }),
                );
            }
            ends[i] = *route.last().unwrap();
            routes.push(route);
        }
        let leaf = self.leaf(pp, layer, e, &ends);
        let mut args = words(pp);
        args.push(context);
        args.extend(words(message));
        args.extend(words(&leaf));
        let mut frame = self.frame(id, &args);
        let Locals::Wots {
            randomizer,
            digest,
            values,
            ends: slots,
        } = &self.model.functions[id].locals
        else {
            unreachable!()
        };
        set(&mut frame, randomizer, &words(signature.randomizer()));
        set(&mut frame, digest, &words(&encoded));
        set(
            &mut frame,
            values,
            &words(signature.chain_values().as_flattened()),
        );
        set(&mut frame, slots, &words(ends.as_flattened()));
        self.add(id, frame);
        let mut hash = words(pp);
        hash.push(context);
        hash.extend(words(message));
        hash.extend(words(signature.randomizer()));
        hash.extend(words(&encoded));
        self.hash(c::HASH_MESSAGE + layer, hash);
        for i in 0..58 {
            let start = codeword[i] as usize;
            for (offset, value) in routes[i].iter().enumerate() {
                let position = start + offset;
                let ctx = context | ((i as u64) << 33) | ((position as u64) << 39);
                let mut args = words(pp);
                args.push(ctx);
                args.extend(words(value));
                args.extend(words(&ends[i]));
                let mut frame = self.frame(c::CHAIN + position, &args);
                if position < 3 {
                    let next = &routes[i][offset + 1];
                    let Locals::Chain { next: slots } =
                        &self.model.functions[c::CHAIN + position].locals
                    else {
                        unreachable!()
                    };
                    set(&mut frame, slots, &words(next));
                    let mut hash = words(pp);
                    hash.push(ctx);
                    hash.extend(words(value));
                    hash.extend(words(next));
                    self.hash(c::HASH_CHAIN, hash);
                }
                self.add(c::CHAIN + position, frame);
            }
        }
        leaf
    }

    fn leaf(&mut self, pp: &Digest, layer: usize, e: u32, ends: &[Digest; 58]) -> Digest {
        let context = u64::from(e) | ((layer as u64) << 32);
        let address = native::address(&native::tweak(
            native::TWEAK_LEAF,
            native::layer_hi(layer, 0),
            e,
        ));
        let message = [pp.as_slice(), address.as_slice(), ends.as_flattened()].concat();
        let data = words(&message);
        assert_eq!(data.len(), 120);
        let mut state = [0u64; 25];
        let mut intermediates = Vec::with_capacity(175);
        for block in 0..8 {
            let mut input = [0u64; 17];
            if block < 7 {
                input.copy_from_slice(&data[17 * block..17 * (block + 1)]);
            } else {
                input[0] = data[119];
                input[1] = 1;
                input[16] = 1 << 63;
            }
            let previous = state;
            for (s, &x) in state.iter_mut().zip(&input) {
                *s ^= x;
            }
            tracing::info_span!("Keccak evaluation").in_scope(|| keccak256::keccak_f(&mut state));
            let mut args = previous.to_vec();
            args.extend(input);
            if block < 7 {
                args.extend(state);
                intermediates.extend(state);
                self.hash(c::ABSORB, args);
            } else {
                args.extend_from_slice(&state[..2]);
                self.hash(c::FINISH, args);
            }
        }
        let leaf = digest(&state);
        let mut args = words(pp);
        args.push(context);
        args.extend(words(ends.as_flattened()));
        args.extend(words(&leaf));
        let mut frame = self.frame(c::LEAF, &args);
        let Locals::Leaf { states } = &self.model.functions[c::LEAF].locals else {
            unreachable!()
        };
        set(&mut frame, states, &intermediates);
        self.add(c::LEAF, frame);
        leaf
    }

    fn path(
        &mut self,
        pp: &Digest,
        layer: usize,
        e: u32,
        leaf: Digest,
        siblings: &[Digest; 16],
        expected: Option<Digest>,
    ) -> Digest {
        let (mut index, mut value) = (e, leaf);
        let mut steps = Vec::with_capacity(16);
        for (level, sibling) in siblings.iter().enumerate() {
            let children = if index & 1 == 0 {
                [value, *sibling]
            } else {
                [*sibling, value]
            };
            let next = tracing::info_span!("Keccak evaluation").in_scope(|| {
                native::th(
                    pp,
                    &native::tweak(
                        native::TWEAK_NODE,
                        native::layer_hi(layer, (level + 1) as u32),
                        index >> 1,
                    ),
                    children.as_flattened(),
                )
            });
            steps.push((index, value, *sibling, next, children));
            index >>= 1;
            value = next;
        }
        let expected = expected.unwrap_or(value);
        for (level, (index, current, sibling, next, children)) in steps.into_iter().enumerate() {
            let context = u64::from(index) | ((layer as u64) << 32) | ((level as u64) << 33);
            let mut args = words(pp);
            args.push(context);
            args.extend(words(&current));
            args.extend(words(&expected));
            let mut frame = self.frame(c::PATH, &args);
            let Locals::Path {
                sibling: slots,
                next: next_slots,
            } = &self.model.functions[c::PATH].locals
            else {
                unreachable!()
            };
            set(&mut frame, slots, &words(&sibling));
            set(&mut frame, next_slots, &words(&next));
            self.add(c::PATH, frame);
            let next_context =
                u64::from(index >> 1) | ((layer as u64) << 32) | (((level + 1) as u64) << 33);
            let mut args = words(pp);
            args.push(next_context);
            args.extend(words(children.as_flattened()));
            args.extend(words(&next));
            self.hash(c::HASH_NODE, args);
        }
        let context = u64::from(e >> 16) | ((layer as u64) << 32) | (16u64 << 33);
        let mut args = words(pp);
        args.push(context);
        args.extend(words(&value));
        args.extend(words(&expected));
        let frame = self.frame(c::PATH_DONE, &args);
        self.add(c::PATH_DONE, frame);
        value
    }

    fn verify(&mut self, address: usize, claim: &Claim, signature: &LeanXmssSignature) {
        let pp: Digest = claim.public_key[16..].try_into().unwrap();
        let root: Digest = claim.public_key[..16].try_into().unwrap();
        let index = signature.leaf_index();
        let bottom = native::sig_bottom(signature);
        let top = native::sig_top(signature);
        let bottom_leaf = self.wots(&pp, 0, index, &claim.message, bottom);
        let bottom_root = self.path(&pp, 0, index, bottom_leaf, bottom.path(), None);
        let top_leaf = self.wots(&pp, 1, index >> 16, &bottom_root, top);
        self.path(&pp, 1, index >> 16, top_leaf, top.path(), Some(root));
        let mut frame = self.frame(c::VERIFY, &[address as u64]);
        let Locals::Verify {
            public_key,
            message,
            index: slot,
            bottom_leaf: bl,
            bottom_root: br,
            top_leaf: tl,
        } = &self.model.functions[c::VERIFY].locals
        else {
            unreachable!()
        };
        set(&mut frame, public_key, &words(&claim.public_key));
        set(&mut frame, message, &words(&claim.message));
        set(&mut frame, &[*slot], &[u64::from(index)]);
        set(&mut frame, bl, &words(&bottom_leaf));
        set(&mut frame, br, &words(&bottom_root));
        set(&mut frame, tl, &words(&top_leaf));
        self.add(c::VERIFY, frame);
    }
}

impl XmssProgram {
    /// Signatures are prover witnesses; only the claims become read-once public cells.
    /// Invalid signatures may produce an execution, whose proof must fail verification.
    pub fn solve(
        &self,
        claims: &[Claim],
        signatures: &[LeanXmssSignature],
    ) -> Result<(Statement, Execution)> {
        let _span = tracing::info_span!("Solve XMSS").entered();
        if claims.len() != signatures.len() || claims.len() > u32::MAX as usize {
            return Err(Error::Statement("XMSS batch shape"));
        }
        let mut execution = Execution::new(&self.compiled);
        for id in KECCAK_COMPONENTS {
            execution.set_prover(
                id,
                GenericComponentProver::keccak(self.compiled.component(id)),
            );
        }
        let mut solver = Solver {
            model: self,
            execution,
        };
        let mut root = solver.frame(c::ROOT, &[claims.len() as u64]);
        let Locals::Root { done } = &self.functions[c::ROOT].locals else {
            unreachable!()
        };
        done.write(&mut root, claims.is_empty() as u64);
        solver.add(c::ROOT, root);
        for (i, (claim, signature)) in claims.iter().zip(signatures).enumerate() {
            let mut frame = solver.frame(c::BATCH, &[i as u64, (claims.len() - i) as u64]);
            let Locals::Batch { remaining, done } = &self.functions[c::BATCH].locals else {
                unreachable!()
            };
            frame[remaining.0 as usize] = (claims.len() - i - 1) as u64;
            done.write(&mut frame, (i + 1 == claims.len()) as u64);
            solver.add(c::BATCH, frame);
            solver.verify(i, claim, signature);
        }
        let frame = solver.frame(c::BATCH_DONE, &[claims.len() as u64, 0]);
        solver.add(c::BATCH_DONE, frame);
        let counts = solver
            .execution
            .components
            .iter()
            .map(|s| {
                u32::try_from(s.instances.len())
                    .map_err(|_| Error::Statement("XMSS component count"))
            })
            .collect::<Result<Vec<_>>>()?;
        let statement = Statement {
            counts,
            public_input: vec![claims.len() as u64],
            initial_ram: Vec::new(),
            final_ram: Vec::new(),
            read_once: claims.iter().map(Claim::words).collect(),
            log_inv_rate: 1,
        };
        self.program.layout(&statement)?;
        Ok((statement, solver.execution))
    }
}
