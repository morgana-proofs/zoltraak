//! Sponge wiring around Flock's restored compact, eight-way Keccak encoder.
//! Only absorption/padding and the chain-address increment use the Boolean DSL.
use flock_core::{
    circuit::{
        boolean::{BooleanGate, CircuitBuilder, ColumnRole, ColumnSchema, ColumnVisitor},
        builder::{GateType, SlotWitness},
    },
    field::F128,
    lincheck::LincheckCircuit,
    schedule::TableType,
    union::SlotWitnessDest,
};
use flock_prover::r1cs_hashes::keccak;

#[derive(Clone)]
pub enum Gate {
    Boolean(BooleanGate),
    Permutation(TableType),
}
impl Gate {
    pub fn permutation(nu: usize) -> Self {
        Self::Permutation(keccak::permutation_table(nu))
    }
    pub fn name(&self) -> &str {
        match self {
            Self::Boolean(g) => g.name(),
            Self::Permutation(_) => "leanxmss.keccak_f",
        }
    }
    pub fn k_log(&self) -> usize {
        match self {
            Self::Boolean(g) => g.k_log(),
            Self::Permutation(_) => keccak::K_LOG,
        }
    }
    pub fn lincheck(&self) -> &dyn LincheckCircuit {
        match self {
            Self::Boolean(g) => g.r1cs().csc_lincheck_circuit(),
            Self::Permutation(_) => &keccak::KeccakLincheckCircuit,
        }
    }
    pub fn pack_into(&self, rows: &[Box<[F128]>], mut dst: SlotWitnessDest<'_>) -> Vec<u8> {
        // The full-height PCS commits dead rows; write them as zeros.
        dst.elide_padding_writes = false;
        match self {
            Self::Boolean(g) => g.pack_into(rows, dst),
            Self::Permutation(_) => {
                let capacity = dst.z.len() >> (keccak::K_LOG - 7);
                let states = rows
                    .iter()
                    .map(|r| keccak::lanes_to_state(&lanes(r)))
                    .collect::<Vec<_>>();
                keccak::generate_witness_batch_major_into(
                    &states,
                    capacity.trailing_zeros() as usize,
                    dst,
                )
            }
        }
    }
}
fn lanes(i: &[F128]) -> [u64; 25] {
    std::array::from_fn(|j| if j % 2 == 0 { i[j / 2].lo } else { i[j / 2].hi })
}
fn words(bytes: &[u8], o: &mut Vec<F128>) {
    for b in bytes.chunks_exact(16) {
        o.push(F128::new(
            u64::from_le_bytes(b[..8].try_into().unwrap()),
            u64::from_le_bytes(b[8..].try_into().unwrap()),
        ));
    }
}
impl GateType for Gate {
    type Row = Box<[F128]>;
    type Hint = ();
    fn table(&self) -> TableType {
        match self {
            Self::Boolean(g) => g.table(),
            Self::Permutation(t) => t.clone(),
        }
    }
    fn eval(&self, i: &[F128], _: &(), o: &mut Vec<F128>) -> Self::Row {
        match self {
            Self::Boolean(g) => g.eval(i, &(), o),
            Self::Permutation(_) => {
                assert_eq!(i.len(), 13);
                assert_eq!(i[12].hi, 0, "Keccak word padding");
                let mut state = lanes(i);
                for r in 0..24 {
                    keccak::keccak_round_lanes(&mut state, r);
                }
                for j in 0..13 {
                    o.push(F128::new(
                        state[2 * j],
                        state.get(2 * j + 1).copied().unwrap_or(0),
                    ));
                }
                i.to_vec().into_boxed_slice()
            }
        }
    }
    fn witness(&self, _: &[Self::Row], _: usize) -> SlotWitness {
        SlotWitness::DeferredToRows
    }
}
struct AbsorbColumns<T> {
    state: Vec<[T; 128]>,
    message: Vec<[T; 128]>,
    out: Vec<[T; 128]>,
}
struct Absorb {
    len: usize,
    shift: usize,
}
impl ColumnSchema for Absorb {
    type Cols<T> = AbsorbColumns<T>;
    fn columns<V: ColumnVisitor>(&self, v: &mut V) -> Self::Cols<V::Value> {
        AbsorbColumns {
            state: (0..13)
                .map(|j| v.word_aligned(&format!("s{j}"), ColumnRole::Input, 128))
                .collect(),
            message: (0..(self.shift + self.len).div_ceil(16))
                .map(|j| v.word_aligned(&format!("m{j}"), ColumnRole::Input, 128))
                .collect(),
            out: (0..13)
                .map(|j| v.word_aligned(&format!("o{j}"), ColumnRole::Output, 128))
                .collect(),
        }
    }
}
pub fn absorb(len: usize, shift: usize, last: bool, nu: usize) -> Gate {
    assert!(len <= 136 && (!last || len < 136) && matches!(shift, 0 | 8));
    let n = (shift + len).div_ceil(16);
    let compiled = CircuitBuilder::compile(Absorb { len, shift }, |b, c| {
        for j in 0..1664 {
            let mut e = if j < 1600 {
                c.state[j / 128][j % 128].into()
            } else {
                b.zero()
            };
            if j < len * 8 {
                let m = j + shift * 8;
                e = b.xor2(e, c.message[m / 128][m % 128]);
            }
            if last && (j == len * 8 || j == 1087) {
                e = b.xor2(e, b.one());
            }
            b.define_linear(c.out[j / 128][j % 128], e);
        }
    });
    let inputs = (0..13)
        .map(|j| format!("s{j}"))
        .chain((0..n).map(|j| format!("m{j}")))
        .collect::<Vec<_>>();
    let outputs = (0..13).map(|j| format!("o{j}")).collect::<Vec<_>>();
    let g = BooleanGate::new(
        &format!("leanxmss.absorb{len}.{shift}.{last}"),
        compiled.circuit(),
        &inputs.iter().map(String::as_str).collect::<Vec<_>>(),
        &outputs.iter().map(String::as_str).collect::<Vec<_>>(),
        nu,
    )
    .unwrap()
    .with_native(move |i, o| {
        let mut s = Vec::new();
        for w in &i[..13] {
            s.extend(w.lo.to_le_bytes());
            s.extend(w.hi.to_le_bytes());
        }
        let mut m = Vec::new();
        for w in &i[13..] {
            m.extend(w.lo.to_le_bytes());
            m.extend(w.hi.to_le_bytes());
        }
        for j in 0..len {
            s[j] ^= m[shift + j];
        }
        if last {
            s[len] ^= 1;
            s[135] ^= 0x80;
        }
        s[200..].fill(0);
        words(&s, o);
    })
    .with_zeroed_linear_words();
    Gate::Boolean(g)
}
struct SendColumns<T> {
    input: [[T; 128]; 3],
    next: [T; 128],
}
struct Send;
impl ColumnSchema for Send {
    type Cols<T> = SendColumns<T>;
    fn columns<V: ColumnVisitor>(&self, v: &mut V) -> Self::Cols<V::Value> {
        SendColumns {
            input: std::array::from_fn(|j| {
                v.word_aligned(&format!("i{j}"), ColumnRole::Input, 128)
            }),
            next: v.word_aligned("next", ColumnRole::Output, 128),
        }
    }
}
pub fn step_send(nu: usize) -> Gate {
    let c = CircuitBuilder::compile(Send, |b, c| {
        for j in 0..128 {
            let e = match j {
                61 => b.xor2(c.input[1][61], b.one()),
                62 => b.xor2(c.input[1][62], c.input[1][61]),
                _ => c.input[1][j].into(),
            };
            b.define_linear(c.next[j], e);
        }
    });
    Gate::Boolean(
        BooleanGate::new(
            "leanxmss.step_send",
            c.circuit(),
            &["i0", "i1", "i2"],
            &["next"],
            nu,
        )
        .unwrap()
        .with_zeroed_linear_words(),
    )
}
