//! Direct Keccak leanXMSS circuit, adapted from Flock d5050a6's BLAKE3 circuit.
//! Uses upstream Boolean gates, wiring, tuple bus, Ligerito PCS and verification.
//! MIT OR Apache-2.0; see README.txt for the exact changes.
#![allow(dead_code)]
use flock_core::field::F128;
use flock_core::{
    challenger::FsChallenger,
    circuit::{
        builder::{CircuitShape, CircuitWitness, FillPlan, ShapeBuilder, SlotId, Wire},
        bus::{BusDirection, BusTerm, RowTag},
    },
    lincheck::LincheckCircuit,
    merkle::HashKind,
    pcs::{
        Commitment, LOG_PACKING, PcsParams,
        ligerito::{LigeritoProfile, embedded_initial_k_or_default},
    },
    union::UnionInstance,
    verifier::FlockVerifyError,
};

use super::{
    gadgets::{
        address_gate, address_step_gate, chain_gate, chain_io, codeword_gate,
        layer_address_constants, swap_gate,
    },
    hash::{self, Gate},
    reference::{
        CHAIN_END, HEIGHT, PublicKey, Signature, TARGET_SUM, V, Value, XmssHash, chain_address,
        codeword, layer_root, le128, msg_address, th,
    },
};
use flock_prover::prover::UnionSlotProverInput;

/// Chain steps per layer: every codeword takes exactly this many.
pub const STEPS: usize = V * CHAIN_END - TARGET_SUM;
/// Keccak rate blocks for `P ‖ A_leaf ‖ end_0 ‖ … ‖ end_57`.
pub const LEAF_BLOCKS: usize = (16 * (2 + V)) / 136 + 1;
/// Compressions per signature: both layers' chain steps, leaves and paths,
/// and the two message digests.
pub const COMPRESSIONS_PER_SIGNATURE: usize = 2 * (STEPS + LEAF_BLOCKS + HEIGHT) + 2;

pub(crate) const FIAT_SHAMIR_DOMAIN: &[u8] = b"zoltraak-pure-flock-leanxmss-keccak-compact-v2";

/// One signer's public statement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Statement {
    pub pk: PublicKey,
    pub msg: [u8; 32],
}

/// Where one online input (or one public word) comes from.
#[derive(Clone, Copy, Debug)]
enum Source {
    Const(F128),
    Pp(usize),
    Root(usize),
    /// Half `h` (bytes `16h..16h+16`) of signer `s`'s message.
    Msg(usize, usize),
    Idx(usize),
    Rho(usize, usize),
    Sibling(usize, usize, usize),
    /// Signer, layer, chain: the revealed value and the end.
    Start(usize, usize, usize),
    End(usize, usize, usize),
    /// Signer, layer, step row, word (`[A, v, c]`).
    Step(usize, usize, usize, usize),
}

/// One layer's chain values: the revealed values, the ends, and the step
/// rows' `[A(µ), v, c]` in chain order.
struct LayerPlan {
    starts: [F128; V],
    ends: [F128; V],
    steps: Vec<[F128; 3]>,
}

/// Walks both layers natively: every chain from its digit to the end.
fn signature_plan(statement: &Statement, sig: &Signature) -> [LayerPlan; 2] {
    let hash = XmssHash::Keccak;
    let pp = statement.pk.pp;
    let mut msg = statement.msg.to_vec();
    std::array::from_fn(|layer| {
        let e = if layer == 0 {
            sig.idx
        } else {
            sig.idx >> HEIGHT
        };
        let ls = &sig.layers[layer];
        let digest = th(hash, &pp, &msg_address(layer, e), &[&msg, &ls.rho]);
        let digits = codeword(&digest).expect("the signature does not verify");
        let mut ends = [F128::ZERO; V];
        let mut steps = Vec::with_capacity(STEPS);
        for (c, end) in ends.iter_mut().enumerate() {
            let mut v = ls.y[c];
            for step in digits[c] as usize..CHAIN_END {
                let a = chain_address(layer, e, step);
                steps.push([word(&a), word(&v), word(&le128(c))]);
                v = th(hash, &pp, &a, &[&v, &le128(c)]);
            }
            *end = word(&v);
        }
        assert_eq!(steps.len(), STEPS, "the digits are not a codeword");
        if layer == 0 {
            msg = layer_root(hash, &pp, 0, e, &msg, ls, &mut None)
                .unwrap()
                .to_vec();
        }
        LayerPlan {
            starts: ls.y.each_ref().map(word),
            ends,
            steps,
        }
    })
}

/// A 16-byte value as a wire word: little-endian, four `u32`s per word,
/// in the same byte order as the signature codec.
pub fn word(v: &Value) -> F128 {
    let x = u128::from_le_bytes(*v);
    F128::new(x as u64, (x >> 64) as u64)
}

/// The `n`-signature circuit: its shape, the online-phase plan and how the
/// prover packs each slot.
pub struct XmssCircuit {
    n: usize,
    nu: usize,
    shape: CircuitShape,
    plan: FillPlan,
    gadgets: Vec<(SlotId, Gate)>,

    inputs: Vec<Source>,
    publics: Vec<Source>,
}

/// Records each declared input's source alongside the shape.
struct Builder {
    sb: ShapeBuilder,
    inputs: Vec<Source>,
    publics: Vec<Source>,
}

impl Builder {
    /// A signer's public parameter, root or message word.
    fn statement_word(&mut self, source: Source) -> Wire {
        self.public(source)
    }

    fn input(&mut self, source: Source) -> Wire {
        self.inputs.push(source);
        self.sb.input()
    }

    fn public(&mut self, source: Source) -> Wire {
        self.inputs.push(source);
        self.publics.push(source);
        self.sb.public_input()
    }

    fn constant(&mut self, v: F128) -> Wire {
        self.inputs.push(Source::Const(v));
        self.publics.push(Source::Const(v));
        self.sb.fixed_public_input(v)
    }
}

/// The constant wires every signature shares.
struct Constants {
    zero: Wire,
    address: [Vec<Wire>; 2],
}

/// The low bit of an address word's chain step field (bits 61..62 of its
/// low half: byte 7 is `tag + 32·step`).
const STEP_FIELD: u32 = 61;

/// Positions within [`layer_address_constants`].
const MSG: usize = 0;
const CHAIN: usize = 1;
const LEAF: usize = 2;
const fn node(level: usize) -> usize {
    2 + level
}

/// One gate kind, declared as as many slots of `2^nu` rows as its count
/// needs; gates fill the slots in order.
struct Kind {
    slots: Vec<SlotId>,
    capacity: usize,
    used: usize,
}

impl Kind {
    fn next(&mut self) -> SlotId {
        let slot = self.slots[self.used / self.capacity];
        self.used += 1;
        slot
    }
}

/// The declared gate kinds. Chain steps and the other compressions are the
/// same gate in separate slots: a bus port covers whole slots.
struct Slots {
    step: Kind,
    hash: Kind,
    digest: Kind,
    leaf_even: Kind,
    leaf_odd: Kind,
    leaf_last: Kind,
    permutation: Kind,
    step_send: Kind,
    chain: Kind,
    swap: Kind,
    codeword: Kind,
    address: Kind,
    address_step: Kind,
}

/// Gates of each kind per signature, in [`Slots`] order.
const GADGETS_PER_SIGNATURE: [usize; 13] = [136, 33, 1, 8, 6, 2, 186, 136, 116, 32, 2, 6, 32];
fn layout_kinds(n: usize, gates: &[Gate; 13]) -> Vec<(usize, usize)> {
    gates
        .iter()
        .zip(GADGETS_PER_SIGNATURE)
        .map(|(g, k)| (n * k, g.k_log()))
        .collect()
}
fn plan_nu(kinds: &[(usize, usize)]) -> usize {
    (3..=16)
        .min_by(|&a, &b| layout_cost(kinds, a).total_cmp(&layout_cost(kinds, b)))
        .unwrap()
}

// Inherit the upstream layout heuristic unchanged. Its constants were fitted
// upstream for BLAKE3 on M4, not to these fixtures or this VM. It is only a
// layout choice; it is not a performance prediction for the Keccak gates.
const COMMITTED_FRACTION: f64 = 0.73;
fn layout_cost(kinds: &[(usize, usize)], nu: usize) -> f64 {
    let (mut bits, mut columns) = (0f64, 0f64);
    for &(count, k_log) in kinds {
        let slots = count.div_ceil(1 << nu).max(1) as f64;
        bits += slots * (1u128 << (nu + k_log)) as f64;
        columns += slots * (1u64 << k_log.saturating_sub(LOG_PACKING)) as f64;
    }
    let dense = COMMITTED_FRACTION * bits / (1u64 << LOG_PACKING) as f64;
    // ⌈log2(dense)⌉ without `f64::log2`: the verifier re-runs this planner, and
    // `log2` comes from the platform's libm, which need not round the same
    // way everywhere. Rounding `dense` up first gives the same exponent
    // (`2^m ≥ x` iff `2^m ≥ ⌈x⌉`), and the IEEE arithmetic above rounds the
    // same on every platform.
    let m_words = ((dense.ceil() as u64).next_power_of_two().trailing_zeros() as usize).max(1);
    let ligerito = (10.4e-6 * (1u64 << m_words) as f64).max(75.0);
    0.39 * bits / 1e6 + 0.124 * columns + ligerito
}

/// The gate kinds at `nu`, in [`Slots`] order. The two compression kinds
/// share one gate: building it is most of the circuit's setup. Every kind
/// drops its degree-one words (inputs, copied or XORed outputs, the pin's
/// word) from the zerocheck; chain, address and address-step have no other
/// word.
fn gates(nu: usize) -> [Gate; 13] {
    [
        hash::absorb(64, 0, true, nu),
        hash::absorb(64, 0, true, nu),
        hash::absorb(80, 0, true, nu),
        hash::absorb(136, 0, false, nu),
        hash::absorb(136, 8, false, nu),
        hash::absorb(8, 8, true, nu),
        Gate::permutation(nu),
        hash::step_send(nu),
        Gate::Boolean(chain_gate(nu).unwrap().with_zeroed_linear_words()),
        Gate::Boolean(swap_gate(nu).unwrap().with_zeroed_linear_words()),
        Gate::Boolean(codeword_gate(nu).unwrap().with_zeroed_linear_words()),
        Gate::Boolean(address_gate(nu).unwrap().with_zeroed_linear_words()),
        Gate::Boolean(address_step_gate(nu).unwrap().with_zeroed_linear_words()),
    ]
}

/// Declares every gate kind, the counts in [`Slots`] order, each over
/// `⌈count/2^nu⌉` slots (at least one), and the bus ports of the step and
/// chain slots. Returns the kinds and every slot with its gate.
fn declare_slots(
    b: &mut Builder,
    nu: usize,
    counts: &[usize],
    kinds: [Gate; 13],
) -> (Slots, Vec<(SlotId, Gate)>) {
    let mut gadgets = Vec::new();
    let mut declared: Vec<Kind> = kinds
        .into_iter()
        .zip(counts)
        .map(|(gate, &count)| {
            let slots = (0..count.div_ceil(1 << nu).max(1))
                .map(|_| {
                    let id = b.sb.slot(gate.clone());
                    gadgets.push((id, gate.clone()));
                    id
                })
                .collect();
            Kind {
                slots,
                capacity: 1 << nu,
                used: 0,
            }
        })
        .collect();
    let mut take = || declared.remove(0);
    let slots = Slots {
        step: take(),
        hash: take(),
        digest: take(),
        leaf_even: take(),
        leaf_odd: take(),
        leaf_last: take(),
        permutation: take(),
        step_send: take(),
        chain: take(),
        swap: take(),
        codeword: take(),
        address: take(),
        address_step: take(),
    };
    // Rows are emitted layer by layer, so the `k`-th row of a kind (over its
    // slots) belongs to layer `k / per_layer`: that index is the tuple's `S`.
    let tag = |slot: usize, div: usize, modulo: usize| {
        BusTerm::row(RowTag {
            offset: (slot << nu) as u64,
            div: div as u64,
            modulo: modulo as u64,
        })
    };
    for (i, &id) in slots.step.slots.iter().enumerate() {
        let layer = tag(i, STEPS, 0);
        b.sb.bus_port(
            id,
            BusDirection::Recv,
            vec![
                layer,
                BusTerm::word(16),
                BusTerm::word(14),
                BusTerm::word(15),
            ],
        );
    }
    for (i, &id) in slots.step_send.slots.iter().enumerate() {
        let layer = tag(i, STEPS, 0);
        b.sb.bus_port(
            id,
            BusDirection::Send,
            vec![layer, BusTerm::word(0), BusTerm::word(3), BusTerm::word(2)],
        );
    }
    let step3 = F128::new(3 << STEP_FIELD, 0);
    for (i, &id) in slots.chain.slots.iter().enumerate() {
        let (layer, chain) = (tag(i, V, 0), tag(i, 1, V));
        b.sb.bus_port(
            id,
            BusDirection::Send,
            vec![
                layer,
                chain,
                BusTerm::word(chain_io::S),
                BusTerm::word(chain_io::X),
            ],
        );
        b.sb.bus_port(
            id,
            BusDirection::Recv,
            vec![
                layer,
                chain,
                BusTerm::word(chain_io::A).plus(step3),
                BusTerm::word(chain_io::E),
            ],
        );
    }
    (slots, gadgets)
}

fn declare_constants(b: &mut Builder) -> Constants {
    // The bus's counting argument (`docs/tuple-bus-design.md` §2.3) needs
    // A(0)'s step field to be zero: the chain row builds A(d_c) by XOR,
    // while a step adds 1 mod 4. `a_chain` is this constant's address.
    debug_assert!(
        (0..2).all(|layer| {
            word(&layer_address_constants(layer)[CHAIN]).lo >> STEP_FIELD & 3 == 0
        }),
        "A(0) has a nonzero step field"
    );
    Constants {
        zero: b.constant(F128::ZERO),
        address: [0, 1].map(|layer| {
            layer_address_constants(layer)
                .iter()
                .map(|c| b.constant(word(c)))
                .collect()
        }),
    }
}

impl XmssCircuit {
    /// The circuit for `n ≥ 1` signatures, its slot height from [`plan_nu`].
    pub fn new(n: usize) -> Self {
        assert!(n >= 1);
        let preliminary = gates(3);
        let kinds = layout_kinds(n, &preliminary);
        let nu = plan_nu(&kinds);
        drop(preliminary);
        let mut b = Builder {
            sb: ShapeBuilder::new(nu),
            inputs: Vec::new(),
            publics: Vec::new(),
        };
        b.sb.prune_unwired();
        b.sb.open_public_columns();
        b.sb.pack_live_slots();
        let counts: Vec<usize> = kinds.iter().map(|&(count, _)| count).collect();
        let (mut slots, gadgets) = declare_slots(&mut b, nu, &counts, gates(nu));
        let constants = declare_constants(&mut b);
        for s in 0..n {
            let island = b.sb.begin_island();
            signature(&mut b, &mut slots, &constants, s);
            b.sb.end_island(island);
        }
        let shape = b.sb.finish().expect("the leanXMSS circuit is well formed");
        let plan = shape.fill_plan();
        XmssCircuit {
            n,
            nu,
            shape,
            plan,
            gadgets,
            inputs: b.inputs,
            publics: b.publics,
        }
    }

    pub fn permutations(&self) -> usize {
        self.gadgets
            .iter()
            .map(|(id, gate)| {
                let per_row = usize::from(gate.name() == "leanxmss.keccak_f");
                per_row * self.shape.counts[self.shape.registry_slot(*id)]
            })
            .sum()
    }

    pub fn signatures(&self) -> usize {
        self.n
    }

    fn challenger(&self) -> FsChallenger {
        FsChallenger::new(FIAT_SHAMIR_DOMAIN)
    }

    /// Each slot has `2^nu` rows.
    pub fn nu(&self) -> usize {
        self.nu
    }

    pub fn shape(&self) -> &CircuitShape {
        &self.shape
    }

    fn resolve(
        source: Source,
        statements: &[Statement],
        sigs: Option<(&[Signature], &[[LayerPlan; 2]])>,
    ) -> F128 {
        let private = || sigs.expect("private inputs need the signatures");
        let sig = |s: usize| &private().0[s];
        match source {
            Source::Const(v) => v,
            Source::Pp(s) => word(&statements[s].pk.pp),
            Source::Root(s) => word(&statements[s].pk.root),
            Source::Msg(s, h) => word(&statements[s].msg[16 * h..16 * h + 16].try_into().unwrap()),
            Source::Idx(s) => F128::new(sig(s).idx as u64, 0),
            Source::Rho(s, l) => word(&sig(s).layers[l].rho),
            Source::Sibling(s, l, k) => word(&sig(s).layers[l].path[k]),
            Source::Start(s, l, c) => private().1[s][l].starts[c],
            Source::End(s, l, c) => private().1[s][l].ends[c],
            Source::Step(s, l, i, k) => private().1[s][l].steps[i][k],
        }
    }

    /// Shared constants, then each signer's public parameter, root and message.
    pub fn public(&self, statements: &[Statement]) -> Vec<F128> {
        assert_eq!(statements.len(), self.n);
        self.publics
            .iter()
            .map(|&src| Self::resolve(src, statements, None))
            .collect()
    }

    /// The online phase: every gate evaluated, rows collected per slot. Each
    /// signature must verify natively; a gadget panics on one that does not.
    pub fn witness(&self, statements: &[Statement], sigs: &[Signature]) -> CircuitWitness {
        assert_eq!((statements.len(), sigs.len()), (self.n, self.n));
        use rayon::prelude::{IntoParallelIterator, ParallelIterator};
        let plans: Vec<[LayerPlan; 2]> = (0..self.n)
            .into_par_iter()
            .map(|s| signature_plan(&statements[s], &sigs[s]))
            .collect();
        let values: Vec<F128> = self
            .inputs
            .iter()
            .map(|&src| Self::resolve(src, statements, Some((sigs, &plans))))
            .collect();
        self.shape.run_filled_deferred(&self.plan, &values, &[])
    }

    /// The union instance. Every used column is committed at full height
    /// (dummy rows as zeros), so the opening takes the block-first transport
    /// instead of materializing the jagged weight.
    pub(crate) fn union(&self) -> UnionInstance<'_> {
        let mut union = UnionInstance::new(&self.shape.registry, self.shape.counts.clone());
        union.set_full_height_commit();
        union
    }

    pub(crate) fn pcs_params(union: &UnionInstance<'_>) -> PcsParams {
        Self::pcs_params_for(union, LigeritoProfile::Fast)
    }

    /// [`Self::pcs_params`] under `profile`, which must be a rate-1/2 one
    /// (`Fast` or `FastAffine`). The recursion tower's leaf proves under
    /// `FastAffine` (`TowerConfig::leaf_profile`), whose affine inner
    /// opening exists only at registered shapes.
    pub(crate) fn pcs_params_for(union: &UnionInstance<'_>, profile: LigeritoProfile) -> PcsParams {
        assert_eq!(profile.log_inv_rate(), 1, "leanXMSS proves at rate 1/2");
        let log_batch_size = embedded_initial_k_or_default(union.dense_m(), profile);
        PcsParams {
            m: union.dense_m(),
            log_inv_rate: 1,
            log_batch_size,
            profile,
            num_lanes: union.commit_lanes(log_batch_size),
            merkle_hash: HashKind::Blake3,
        }
    }

    /// Lincheck circuits in registry order.
    pub(crate) fn lincheck_circuits(&self) -> Vec<&dyn LincheckCircuit> {
        let mut by_slot: Vec<(usize, &dyn LincheckCircuit)> = self
            .gadgets
            .iter()
            .map(|(id, g)| (self.shape.registry_slot(*id), g.lincheck()))
            .collect();
        by_slot.sort_by_key(|&(slot, _)| slot);
        by_slot.into_iter().map(|(_, c)| c).collect()
    }

    /// Each slot's in-place witness driver, in registry order.
    fn slot_inputs<'a>(&'a self, witness: &'a CircuitWitness) -> Vec<UnionSlotProverInput<'a>> {
        let mut by_slot: Vec<(usize, UnionSlotProverInput<'a>)> = self
            .gadgets
            .iter()
            .map(|(id, gate)| {
                let rows = witness.rows::<Gate>(*id);

                (
                    self.shape.registry_slot(*id),
                    UnionSlotProverInput::in_place(
                        move |mut dst| {
                            // Full-height commitment includes dummy rows. Their
                            // bits must be zero even when the union allocator
                            // offers a dirty buffer / padding-write elision.
                            dst.elide_padding_writes = false;
                            gate.pack_into(rows, dst)
                        },
                        gate.lincheck(),
                    ),
                )
            })
            .collect();
        by_slot.sort_by_key(|&(slot, _)| slot);
        by_slot.into_iter().map(|(_, input)| input).collect()
    }

    pub fn prove(&self, witness: &CircuitWitness) -> XmssProof {
        self.prove_with_profile(witness, LigeritoProfile::Fast)
    }

    /// [`Self::prove`] under the PCS profile `profile` (see
    /// [`Self::pcs_params_for`]).
    pub(crate) fn prove_with_profile(
        &self,
        witness: &CircuitWitness,
        profile: LigeritoProfile,
    ) -> XmssProof {
        let union = self.union();
        let pcs = Self::pcs_params_for(&union, profile);
        let mut challenger = self.challenger();
        let (proof, commitment, _claims) = prove_circuit(
            &union,
            &self.shape.circuit,
            &witness.public,
            &pcs,
            self.slot_inputs(witness),
            Vec::new(),
            &mut challenger,
        );
        XmssProof { proof, commitment }
    }

    /// Verify `proof` for `statements`, one per signature the circuit was
    /// built for. A wrong count is a rejection
    /// ([`FlockVerifyError::CircuitMismatch`]: the statement does not fit
    /// the circuit), not a panic.
    pub fn verify(
        &self,
        statements: &[Statement],
        proof: &XmssProof,
    ) -> Result<(), FlockVerifyError> {
        if statements.len() != self.n {
            return Err(FlockVerifyError::CircuitMismatch);
        }
        let union = self.union();
        let pcs = Self::pcs_params(&union);
        let mut challenger = self.challenger();
        verify_circuit(
            &union,
            &self.shape.circuit,
            &self.public(statements),
            &self.lincheck_circuits(),
            &proof.commitment,
            &proof.proof,
            &pcs,
            &mut challenger,
        )
        .map(|_| ())
    }
}

#[cfg(target_arch = "aarch64")]
type CircuitProof = flock_core::proof::R1csProofCircuitMergedAg;
#[cfg(not(target_arch = "aarch64"))]
type CircuitProof = flock_core::proof::R1csProofCircuitMerged;

#[cfg(not(target_arch = "aarch64"))]
use {
    flock_core::verifier::verify_ligerito_union_circuit as verify_circuit,
    flock_prover::prover::prove_fast_ligerito_union_circuit as prove_circuit,
};
#[cfg(target_arch = "aarch64")]
use {
    flock_core::verifier::verify_ligerito_union_circuit_ag as verify_circuit,
    flock_prover::prover::prove_fast_ligerito_union_circuit_ag as prove_circuit,
};

/// A proof that `n` signatures verify (the AG zerocheck on aarch64, RS
/// elsewhere).
pub struct XmssProof {
    pub proof: CircuitProof,
    pub commitment: Commitment,
}

fn permute(b: &mut Builder, slots: &mut Slots, state: &[Wire]) -> Vec<Wire> {
    b.sb.gate(slots.permutation.next(), state)
}
fn absorb(b: &mut Builder, kind: &mut Kind, state: &[Wire], message: &[Wire]) -> Vec<Wire> {
    let inputs = state.iter().chain(message).copied().collect::<Vec<_>>();
    b.sb.gate(kind.next(), &inputs)
}
fn short_hash(
    b: &mut Builder,
    slots: &mut Slots,
    k: &Constants,
    message: &[Wire],
    bottom: bool,
) -> Wire {
    let state = [k.zero; 13];
    let state = absorb(
        b,
        if bottom {
            &mut slots.digest
        } else {
            &mut slots.hash
        },
        &state,
        message,
    );
    permute(b, slots, &state)[0]
}
fn th64(b: &mut Builder, slots: &mut Slots, k: &Constants, m: [Wire; 4]) -> Wire {
    short_hash(b, slots, k, &m, false)
}
fn leaf_hash(b: &mut Builder, slots: &mut Slots, k: &Constants, words: &[Wire]) -> Wire {
    assert_eq!(words.len(), 60);
    let mut state = vec![k.zero; 13];
    for block in 0..7 {
        let start = 136 * block / 16;
        let kind = if block % 2 == 0 {
            &mut slots.leaf_even
        } else {
            &mut slots.leaf_odd
        };
        state = absorb(b, kind, &state, &words[start..start + 9]);
        state = permute(b, slots, &state);
    }
    state = absorb(b, &mut slots.leaf_last, &state, &words[59..]);
    permute(b, slots, &state)[0]
}

/// Signature `s`: wires its inputs and checks both layers, ending at the
/// public root.
fn signature(b: &mut Builder, slots: &mut Slots, k: &Constants, s: usize) {
    let pp = b.statement_word(Source::Pp(s));
    let root = b.statement_word(Source::Root(s));
    let msg = [
        b.statement_word(Source::Msg(s, 0)),
        b.statement_word(Source::Msg(s, 1)),
    ];
    // The shift chain R_j = idx >> j (j = 0..32): R_16 is the top layer's
    // key index, and bit 0 of R_j is the Merkle direction at bit j of idx.
    let mut shifted = vec![b.input(Source::Idx(s))];
    let mut node_address = [Vec::new(), Vec::new()];
    for layer in 0..2 {
        for level in 1..=HEIGHT {
            let slot = slots.address_step.next();
            let out = b.sb.gate(
                slot,
                &[*shifted.last().unwrap(), k.address[layer][node(level)]],
            );
            shifted.push(out[0]);
            node_address[layer].push(out[1]);
        }
    }
    let mut bottom_root = None;
    for layer in 0..2 {
        let e = shifted[HEIGHT * layer];
        let address = |b: &mut Builder, slots: &mut Slots, pos: usize| {
            let slot = slots.address.next();
            b.sb.gate(slot, &[e, k.address[layer][pos]])[0]
        };
        let a_msg = address(b, slots, MSG);
        let a_chain = address(b, slots, CHAIN);
        let a_leaf = address(b, slots, LEAF);
        let rho = b.input(Source::Rho(s, layer));
        // Message digest H0(P ‖ A_msg ‖ M ‖ ρ): 80 bytes at the bottom,
        // 64 at the top (M is the bottom root).
        let digest = match bottom_root {
            None => short_hash(b, slots, k, &[pp, a_msg, msg[0], msg[1], rho], true),
            Some(x) => th64(b, slots, k, [pp, a_msg, x, rho]),
        };
        let slot = slots.codeword.next();
        b.sb.gate(slot, &[digest]);
        // One chain row per chain: its start goes out on the bus, its end
        // comes back and is wired into the leaf.
        let mut digits = digest;
        let mut ends = Vec::with_capacity(V);
        for c in 0..V {
            let x = b.input(Source::Start(s, layer, c));
            let end = b.input(Source::End(s, layer, c));
            let slot = slots.chain.next();
            digits = b.sb.gate(slot, &[digits, a_chain, x, end])[0];
            ends.push(end);
        }
        // The layer's chain steps, in whatever order the digits give.
        for i in 0..STEPS {
            let [a, v, c] = std::array::from_fn(|w| b.input(Source::Step(s, layer, i, w)));
            let state = absorb(b, &mut slots.step, &[k.zero; 13], &[pp, a, v, c]);
            let digest = permute(b, slots, &state)[0];
            b.sb.gate(slots.step_send.next(), &[c, a, digest]);
        }
        // Leaf: 960 bytes, eight Keccak permutations.
        let words: Vec<Wire> = [pp, a_leaf].into_iter().chain(ends).collect();
        let mut node = leaf_hash(b, slots, k, &words);
        for level in 0..HEIGHT {
            let sibling = b.input(Source::Sibling(s, layer, level));
            let dir = shifted[HEIGHT * layer + level];
            let slot = slots.swap.next();
            let lr = b.sb.gate(slot, &[dir, node, sibling]);
            node = th64(b, slots, k, [pp, node_address[layer][level], lr[0], lr[1]]);
        }
        bottom_root = Some(node);
    }
    b.sb.connect(bottom_root.unwrap(), root);
}

#[cfg(test)]
impl XmssCircuit {
    pub(super) fn assert_rows_satisfy(&self, witness: &CircuitWitness) {
        use flock_core::union::SlotWitnessDest;
        for (id, gate) in &self.gadgets {
            let rows = witness.rows::<Gate>(*id);
            let len = 1usize << (self.nu + gate.k_log() - 7);
            let (mut z, mut a, mut b) = (
                vec![F128::ZERO; len],
                vec![F128::ZERO; len],
                vec![F128::ZERO; len],
            );
            gate.pack_into(
                rows,
                SlotWitnessDest {
                    z: &mut z,
                    a: &mut a,
                    b: &mut b,
                    elide_padding_writes: false,
                    dead_padding_unread: false,
                },
            );
            for i in 0..len {
                assert!(
                    a[i].lo & b[i].lo == z[i].lo && a[i].hi & b[i].hi == z[i].hi,
                    "{} packed index {i}",
                    gate.name()
                );
            }
        }
    }
}
