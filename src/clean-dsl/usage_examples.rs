//! Run `cargo test --lib clean_dsl::usage_examples -- --nocapture --test-threads=1`
//! to see the descriptions and emitted Rust for the examples.
#![cfg(test)]

use super::{
    Bag, Builder, Component, Description, Domain, Instruction, Matrix, Program, Term, Val, W64,
    Witness, buffer_op, helpers, join_terminal, scoped, split_witness,
};

buffer_op! {
    fn unpack_pairs(input: 128) -> [[32; 2]; 2] { bytemuck::must_cast(input) }
}

buffer_op! {
    fn pack_pair(x: 32, y: 32) -> 64 { bytemuck::must_cast([x, y]) }
}

buffer_op! {
    fn mix32(x: 32, y: 32) -> 32 {
        (u32::from_le_bytes(x) ^ u32::from_le_bytes(y).rotate_left(1)).to_le_bytes()
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Pairs {
    Separate,
    Packed,
}

scoped! {
    fn mix_pair(b: &mut Builder, x: Val<32>, y: Val<32>, layout: Pairs) {
        let (x, y) = match layout {
            Pairs::Separate => (b.to_wtns(x), b.to_wtns(y)),
            Pairs::Packed => {
                let pair = b.static_advice((x, y), pack_pair());
                let word = b.to_wtns(pair);
                split_witness!(b, word, [32, 32])
            }
        };
        let mixed = b.affine((x, y), mix32());
        let out = join_terminal!(b, [32 => y, 32 => mixed]);
        b.send(out);
    }
}

impl Component<128> for Pairs {
    fn build(&self, b: &mut Builder, input: Val<128>) {
        for [x, y] in b.static_advice((input,), unpack_pairs()) {
            mix_pair(b, x, y, *self);
        }
    }
}

#[test]
fn packed_pairs_vspark() {
    let input = [0x12345678, 0x80000001, 0x01234567, 0x11111111].map(u32::to_le_bytes);
    let expected = [0x80000001, 0x1234567b, 0x11111111, 0x23016745].map(u32::to_le_bytes);
    for layout in [Pairs::Separate, Pairs::Packed] {
        let program = layout.compile();
        let d = program.description();
        let w = program.generate(bytemuck::must_cast::<_, [u8; 16]>(input));
        d.check(&w).unwrap();
        assert_eq!(w.l, expected.concat());
        assert_eq!(
            w.w.len(),
            match layout {
                Pairs::Separate => 32,
                Pairs::Packed => 16,
            }
        );

        let plan = d.vspark();
        let root = plan.targets[6].terms[0].matrix;
        let Matrix::Sum { terms, .. } = &plan.matrices[root] else {
            panic!()
        };
        assert_eq!(terms.len(), 2);
        assert_eq!(terms[0].matrix, terms[1].matrix);
        println!("\n{layout:?}  (offsets in bits, low word first)");
        for (name, bytes) in [("w", &w.w), ("L", &w.l)] {
            let words = bytes
                .as_chunks::<8>()
                .0
                .iter()
                .copied()
                .map(u64::from_le_bytes)
                .collect::<Vec<_>>();
            println!("  {name} = {words:016x?}");
        }
        let show = |terms: &[Term]| {
            terms
                .iter()
                .map(|t| format!("M{}({} → {})", t.matrix, t.source, t.target))
                .collect::<Vec<_>>()
                .join(" ⊕ ")
        };
        for (id, matrix) in plan.matrices.iter().enumerate() {
            match matrix {
                Matrix::Binary { rows, columns } => {
                    print!("  M{id}  {rows}×{}  sample input bits", columns.len());
                    for i in [0, 31, 32, 63] {
                        let outputs = (0..*rows)
                            .filter(|j| columns[i] >> j & 1 == 1)
                            .collect::<Vec<_>>();
                        print!("  {i} → {outputs:?}");
                    }
                    println!();
                }
                Matrix::Sum { rows, cols, terms } => {
                    println!("  M{id}  {rows}×{cols} = {}", show(terms))
                }
                Matrix::MulPower(k) => println!("  M{id}  multiply by x^{k}"),
            }
        }
        println!("  L = {}", show(&plan.targets[6].terms));
    }
}

buffer_op! {
    fn rotate(x: 64) -> 64 { u64::from_le_bytes(x).rotate_left(1).to_le_bytes() }
}

scoped! {
    fn pair(b: &mut Builder, input: W64) -> W64 {
        let mut run = input;
        for _ in 0..2 {
            let rotated = b.affine((run,), rotate());
            run = b.to_wtns(rotated);
            b.assert_and(rotated, rotated, run);
        }
        run
    }
}

scoped! {
    fn round(b: &mut Builder, run: W64) -> W64 {
        let copy = b.to_wtns(run);
        b.assert_and(run, run, copy);
        pair(b, copy)
    }
}

pub(super) struct Repeated;
impl Component<64> for Repeated {
    fn build(&self, b: &mut Builder, input: Val<64>) {
        let mut run = b.to_wtns(input);
        for _ in 0..5 {
            run = round(b, run);
        }
        b.send(run);
    }
}

#[test]
fn nested_helpers() {
    let program = Repeated.compile();
    let d = program.description();
    let w = program.generate(1u64.to_le_bytes());
    d.check(&w).unwrap();
    let widths = |domain| {
        d.layout
            .bags(domain)
            .iter()
            .map(Bag::bits)
            .collect::<Vec<_>>()
    };
    assert_eq!(widths(Domain::Witness), [1024]);
    assert_eq!(widths(Domain::And), [512, 256, 128, 64]);
    // Five 128-bit pairs come first, then the input and the five copies.
    let words = [
        2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 1, 1, 4, 16, 64, 256,
    ];
    assert_eq!(w.w, words.map(u64::to_le_bytes).concat());
    assert_eq!(w.l, 1024u64.to_le_bytes());
    // The first C' bag is four placements of a single 128 x 128 matrix.
    let plan = d.vspark();
    let root = plan.targets[5].terms[0].matrix;
    let super::Matrix::Sum { terms, .. } = &plan.matrices[root] else {
        panic!()
    };
    assert_eq!(terms.len(), 4);
    assert!(terms.iter().all(|t| t.matrix == terms[0].matrix));
    println!("C' bag {terms:?}");
}

buffer_op! {
    fn parity(x: 3) -> 1 { [(x[0].count_ones() & 1) as u8] }
}

pub(super) struct Parity;

impl Component<3> for Parity {
    fn build(&self, b: &mut Builder, input: Val<3>) {
        let x = b.to_wtns(input);
        let p = b.affine((x,), parity());
        let bit = b.to_wtns(p);
        b.assert_and(p, p, bit);
    }
}

#[test]
fn three_bit_parity() {
    let program = Parity.compile();
    let description = program.description();
    let Instruction::Affine(map) = &description.instructions()[1] else {
        panic!()
    };
    assert_eq!(map.columns, [[1]; 3]);
    for x in 0..=255u8 {
        let w = program.generate([x]);
        let value = x & 7;
        let parity = (value.count_ones() & 1) as u8;
        assert_eq!(
            w.w,
            [value, 0, 0, 0, 0, 0, 0, 0, parity, 0, 0, 0, 0, 0, 0, 0]
        );
        assert_eq!(w.c_prime, u64::from(parity).to_le_bytes());
        description.check(&w).unwrap();
    }
    print_lowering(&program, &description);
}

pub(super) struct LimbAddition;

impl Component<128> for LimbAddition {
    fn build(&self, b: &mut Builder, input: Val<128>) {
        let words = b.to_wtns(input);
        let (x0, x1, y0, y1) = split_witness!(b, words, [32, 32, 32, 32]);
        let (lo, carry) = helpers::u32::overflowing_add(b, x0, y0);
        let (hi, overflow) = helpers::u32::carrying_add(b, x1, y1, carry);
        let sum = join_terminal!(b, [32 => lo, 32 => hi]);
        b.send(sum);
        b.send(overflow);
    }
}

#[test]
fn add_with_carry() {
    let program = LimbAddition.compile();
    let d = program.description();
    let [Bag::Scope { children, .. }] = d.layout.bags(Domain::And) else {
        panic!("expected a single 128-bit AND bag");
    };
    assert!(matches!(
        children.as_slice(),
        [
            Bag::Scope {
                name: "overflowing_add",
                ..
            },
            Bag::Scope {
                name: "carrying_add",
                ..
            }
        ]
    ));
    for (x, y) in [
        (0u64, 0u64),
        (0xffff_ffff, 1),
        (u64::MAX, 1),
        (u64::MAX, u64::MAX),
    ] {
        let input: [u8; 16] = bytemuck::must_cast([x.to_le(), y.to_le()]);
        let w = program.generate(input);
        d.check(&w).unwrap();
        let (sum, overflow) = x.overflowing_add(y);
        assert_eq!(
            w.l,
            [sum, u64::from(overflow)].map(u64::to_le_bytes).concat()
        );
        // Two carry words. The intermediate carry is a view of the first.
        assert_eq!(w.w.len(), input.len() + 2 * 8);
        assert_eq!(w.a_prime.len(), 2 * 8);
        println!("{x:#x} + {y:#x} = {sum:#x}, overflow = {overflow}");
    }
    print_lowering(&program, &d);
}

buffer_op! {
    fn unpack(input: 256) -> [128; 2] {
        bytemuck::must_cast(input)
    }
}

// Integer addition is nonlinear over the bits. Advice supplies the proposed sum.
buffer_op! {
    fn integer_add(x: 128, y: 128) -> 128 {
        u128::from_le_bytes(x).wrapping_add(u128::from_le_bytes(y)).to_le_bytes()
    }
}

// Bit i of c is the carry into bit i. The full-adder recurrence is
// c[i+1] = c[i] ^ ((x[i] ^ c[i]) & (y[i] ^ c[i])).
// Align the AND with the next bit. This enforces c[0] = 0 and drops c[128].
buffer_op! {
    fn carry_operands(x: 128, y: 128, sum: 128) -> [128; 3] {
        let [x, y, sum] = [x, y, sum].map(u128::from_le_bytes);
        let c = x ^ y ^ sum;
        [(x ^ c) << 1, (y ^ c) << 1, c ^ (c << 1)].map(u128::to_le_bytes)
    }
}

pub(super) struct IntegerAddition;

impl Component<256> for IntegerAddition {
    fn build(&self, b: &mut Builder, input: Val<256>) {
        let [x, y] = b.static_advice((input,), unpack());
        let sum = b.static_advice((x, y), integer_add());
        let [x, y, sum] = [x, y, sum].map(|v| b.to_wtns(v));

        let [left, right, product] = b.affine((x, y, sum), carry_operands());
        b.assert_and(left, right, product);
    }
}

#[test]
fn integer_addition() {
    let program = IntegerAddition.compile();
    let description = program.description();
    for (x, y, expected) in [
        (1u128, 1u128, 2u128),
        (u64::MAX as u128, 1, 1 << 64),
        (u128::MAX, 1, 0),
    ] {
        let input: [u8; 32] = bytemuck::must_cast([x.to_le(), y.to_le()]);
        let witness = program.generate(input);
        description.check(&witness).unwrap();
        assert_eq!(&witness.w[32..], &expected.to_le_bytes());
        println!("{x:#x} + {y:#x} = {expected:#x}");
    }

    print_lowering(&program, &description);
}

fn print_lowering<const N: usize>(program: &Program<N>, description: &Description) {
    for instruction in description.instructions() {
        match instruction {
            Instruction::Affine(map) => println!("Affine {:?} -> {:?}", map.inputs, map.outputs),
            other => println!("{other:?}"),
        }
    }
    println!("\n{}", program.emit_rust().unwrap());
}

#[test]
fn rejects_incorrect_carries() {
    let description = IntegerAddition.description();
    // Recompute all three operands from each false claim so the AND itself must fail.
    for claim in [[1u128, 1, 0], [0, 0, 1], [u64::MAX as u128, 1, 0]] {
        let [x, y, sum] = claim.map(u128::to_le_bytes);
        let [a, b, c] = (carry_operands().evaluate)((x, y, sum));
        let forged = Witness {
            w: [x, y, sum].concat(),
            a_prime: a.to_vec(),
            b_prime: b.to_vec(),
            c_prime: c.to_vec(),
            ..Witness::default()
        };
        assert!(matches!(
            description.check(&forged),
            Err(crate::Error::Statement("unsatisfied AND constraint"))
        ));
    }
}

// A u48 occupies six little-endian bytes. Use u64 for the arithmetic.
buffer_op! {
    fn addition_words48(input: 96) -> [48; 3] {
        let [x, y]: [[u8; 6]; 2] = bytemuck::must_cast(input);
        let [lhs, rhs] = [x, y].map(|[a, b, c, d, e, f]| {
            u64::from_le_bytes([a, b, c, d, e, f, 0, 0])
        });
        // The sum fits in 49 bits. Keeping six bytes implements addition mod 2^48.
        let sum = (lhs + rhs).to_le_bytes();
        [x, y, *sum.first_chunk::<6>().unwrap()]
    }
}

buffer_op! {
    fn carry_operands48(x: 48, y: 48, sum: 48) -> [48; 3] {
        let [x, y, sum] = [x, y, sum].map(|[a, b, c, d, e, f]| {
            u64::from_le_bytes([a, b, c, d, e, f, 0, 0])
        });
        let c = x ^ y ^ sum;
        // The low 48 rows check carries through c[47]. The carry out is dropped.
        [(x ^ c) << 1, (y ^ c) << 1, c ^ (c << 1)]
            .map(|word| *word.to_le_bytes().first_chunk::<6>().unwrap())
    }
}

pub(super) struct IntegerAddition48;

impl Component<96> for IntegerAddition48 {
    fn build(&self, b: &mut Builder, input: Val<96>) {
        let words = b.static_advice((input,), addition_words48());
        let [x, y, sum] = words.map(|word| b.to_wtns(word));
        let [left, right, product] = b.affine((x, y, sum), carry_operands48());
        b.assert_and(left, right, product);
    }
}

#[test]
fn integer_addition_u48() {
    let low48 = |x: u64| *x.to_le_bytes().first_chunk::<6>().unwrap();
    let program = IntegerAddition48.compile();
    let description = program.description();
    let max = (1u64 << 48) - 1;
    for (x, y, sum) in [(0xffff_ffff, 1, 1 << 32), (max, 1, 0), (max, max, max - 1)] {
        let input: [u8; 12] = bytemuck::must_cast([low48(x), low48(y)]);
        let mut witness = program.generate(input);
        assert_eq!(witness.w, [x, y, sum].map(u64::to_le_bytes).concat());
        assert_eq!(witness.a_prime.len(), 8);
        // Each u48 occupies a word. Its unused witness bits are unconstrained.
        for word in witness.w.as_chunks_mut::<8>().0 {
            word[6..].fill(0xff);
        }
        description.check(&witness).unwrap();
    }
    print_lowering(&program, &description);
}

#[test]
fn u48_overflow_rejects_a_saturating_sum() {
    let max = [0xff; 6];
    let one = [1, 0, 0, 0, 0, 0];
    let program = IntegerAddition48.compile();
    let mut witness = program.generate(bytemuck::must_cast::<_, [u8; 12]>([max, one]));
    // Claim max + 1 = max and recompute the operands from that claim.
    witness.w[16..22].copy_from_slice(&max);
    let [a, b, c] = (carry_operands48().evaluate)((max, one, max));
    witness.a_prime[..6].copy_from_slice(&a);
    witness.b_prime[..6].copy_from_slice(&b);
    witness.c_prime[..6].copy_from_slice(&c);
    assert!(matches!(
        program.description().check(&witness),
        Err(crate::Error::Statement("unsatisfied AND constraint"))
    ));
}

buffer_op! {
    fn unpack_field_row(row: 384) -> [128; 3] {
        bytemuck::must_cast(row)
    }
}

pub(super) struct FieldProduct;

impl Component<384> for FieldProduct {
    fn build(&self, b: &mut Builder, input: Val<384>) {
        let row = b.to_wtns(input);
        let [x, y, product] = b.affine((row,), unpack_field_row());
        b.receive(x);
        b.receive(y);
        b.assert_f128_mult(x, y, product);
        b.send(product);
    }
}

#[test]
fn field_product() {
    use crate::E;
    let program = FieldProduct.compile();
    let description = program.description();
    let x = E::new(0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210);
    let y = E::new(0, 1);
    for (a, b) in [(x, E::ZERO), (E::ONE, x), (y, y), (x, x), (x, y)] {
        let product = (a * b).to_bytes();
        let input: [u8; 48] = bytemuck::must_cast([a.to_bytes(), b.to_bytes(), product]);
        let witness = program.generate(input);
        description.check(&witness).unwrap();
        assert_eq!(witness.w, input);
        assert_eq!(witness.a, a.to_bytes());
        assert_eq!(witness.b, b.to_bytes());
        assert_eq!(witness.c, product);
        assert_eq!(witness.r, input[..32]);
        assert_eq!(witness.l, product);
    }
    // A false claim gets copied into every relevant channel, then fails the row.
    let wrong = program.generate(bytemuck::must_cast::<_, [u8; 48]>([
        y.to_bytes(),
        y.to_bytes(),
        E::ONE.to_bytes(),
    ]));
    assert!(matches!(
        description.check(&wrong),
        Err(crate::Error::Statement("unsatisfied F128 multiplication"))
    ));
    print_lowering(&program, &description);
}
