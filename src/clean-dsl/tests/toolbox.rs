use super::*;

pub(super) struct Mul21;

impl Component<48> for Mul21 {
    fn build(&self, b: &mut Builder, input: Val<48>) {
        buffer_op! { fn factors(x: 48) -> [21; 2] { bytemuck::must_cast(x) } }
        let input = b.to_wtns(input);
        let [x, y] = b.affine((input,), factors());
        let p = helpers::mul21(b, x, y);
        b.send(p);
    }
}

#[test]
fn full_product_uses_21_bit_rows() {
    let program = Mul21.compile();
    let d = program.description();
    let rows: Vec<_> = d
        .instructions()
        .iter()
        .filter_map(|op| match op {
            Instruction::AssertAnd { bits, .. } => Some(*bits),
            _ => None,
        })
        .collect();
    assert_eq!(rows, [21 * 21; 2]);
    let max = (1u64 << 21) - 1;
    for x in [0, 1, 0xa539f, 1 << 20, max] {
        for y in [0, 1, 0x13579b, 1 << 20, max] {
            let mut input = [0; 6];
            input[..3].copy_from_slice(&x.to_le_bytes()[..3]);
            input[3..].copy_from_slice(&y.to_le_bytes()[..3]);
            let w = program.generate(input);
            d.check(&w).unwrap();
            assert_eq!(w.l, (x * y).to_le_bytes());
        }
    }
    let plan = d.vspark();
    let mut w = program.generate([0xff; 6]);
    check_matrices(&plan, &w);
    let offset = d
        .instructions()
        .iter()
        .find_map(|op| match op {
            Instruction::NewWitness { bits: 42, slot, .. } => Some(d.layout.parts(*slot)[0].offset),
            _ => None,
        })
        .unwrap();
    for i in offset..offset + 42 {
        w.w[i / 8] ^= 1 << (i % 8);
        [w.a, w.b, w.c, w.a_prime, w.b_prime, w.c_prime, w.l, w.r] = matrix_outputs(&plan, &w.w);
        assert!(matches!(
            d.check(&w),
            Err(Error::Statement("unsatisfied AND constraint"))
        ));
        w.w[i / 8] ^= 1 << (i % 8);
    }
}

#[test]
fn dynamic_shifts_group_witnesses_and_constraints_per_call() {
    let (mut b, _) = Builder::new(0);
    let x = b.constant::<64>(42u64.to_le_bytes());
    let short = b.constant::<6>([3]);
    let wide = b.constant::<64>(7u64.to_le_bytes());
    let x = helpers::lsh64(&mut b, x, short);
    let x = helpers::rsh64(&mut b, x, short);
    let x = helpers::u64::shl(&mut b, x, wide);
    let x = helpers::u64::shr(&mut b, x, wide);
    b.send(x);

    let d = b.description();
    let [witness, and, field] = [Domain::Witness, Domain::And, Domain::Field].map(|domain| {
        let mut scopes = std::collections::BTreeSet::new();
        for root in d.layout.bags(domain) {
            let Bag::Scope { children, .. } = root else {
                unreachable!()
            };
            for child in children {
                let Bag::Scope { name, id, .. } = child else {
                    panic!("unscoped shift allocation in {domain:?}");
                };
                scopes.insert((*name, *id));
            }
        }
        scopes
    });
    assert_eq!(witness, and);
    assert_eq!(witness, field);
    let names: Vec<_> = witness.into_iter().map(|(name, _)| name).collect();
    assert_eq!(names, ["lsh64", "rsh64", "shl", "shr"]);
    let w = b.generate(&[]).unwrap();
    assert_eq!(w.l, 42u64.to_le_bytes());
    d.check(&w).unwrap();
    check_matrices(&d.vspark(), &w);
}

pub(super) struct WordOps;

impl Component<128> for WordOps {
    fn build(&self, b: &mut Builder, input: Val<128>) {
        use helpers::{u21 as narrow, u64 as word};
        buffer_op! { fn low(x: 64) -> 21 { *x.first_chunk::<3>().unwrap() } }
        let input = b.to_wtns(input);
        let (x, y) = split_witness!(b, input, [64, 64]);
        let a = b.affine((x,), low());
        let n = b.affine((y,), low());
        let one = b.constant::<1>([1]);
        let (sum, carry) = narrow::carrying_add(b, a, n, one);
        let (diff, borrow) = narrow::borrowing_sub(b, a, n, one);
        let sub = narrow::wrapping_sub(b, a, n);
        narrow::assert_wrapping_sub(b, a, n, sub);
        for v in [
            word::shl(b, x, y),
            word::shr(b, x, y),
            helpers::add_const::<9>(b, x),
            zext!(b, 21 => 64, a),
            sext!(b, 21 => 64, a),
        ] {
            b.send(v);
        }
        for v in [
            narrow::shl(b, a, n),
            narrow::shr(b, a, n),
            narrow::xor(b, a, n),
            narrow::shl_const::<9>(b, a),
            narrow::shr_const::<11>(b, a),
            narrow::shl_const::<21>(b, a),
            sum,
            diff,
            sub,
        ] {
            b.send(v);
        }
        b.send(carry);
        b.send(borrow);
    }
}

#[test]
fn shifts_extensions_and_arithmetic() {
    let program = WordOps.compile();
    let d = program.description();
    let mask = (1 << 21) - 1;
    for x in [0u64, 1, 0x8123_4567_89ab_cdef, u64::MAX] {
        for y in (0..=65).chain([1 << 20, 1 << 63, u64::MAX]) {
            let w = program.generate(bytemuck::must_cast::<_, [u8; 16]>([
                x.to_le_bytes(),
                y.to_le_bytes(),
            ]));
            d.check(&w).unwrap();
            let (a, n) = (x & mask, y & mask);
            let expected = [
                if y < 64 { x << y } else { 0 },
                if y < 64 { x >> y } else { 0 },
                x ^ 9,
                a,
                (((a << 43) as i64) >> 43) as u64,
                if n < 21 { (a << n) & mask } else { 0 },
                if n < 21 { a >> n } else { 0 },
                a ^ n,
                (a << 9) & mask,
                a >> 11,
                0,
                (a + n + 1) & mask,
                a.wrapping_sub(n + 1) & mask,
                a.wrapping_sub(n) & mask,
                (a + n + 1) >> 21,
                u64::from(a <= n),
            ];
            assert_eq!(w.l, expected.map(u64::to_le_bytes).concat(), "{x} {y}");
        }
    }
}

#[test]
fn supplied_results_and_underflow() {
    use helpers::u8 as word;
    for (x, y) in [(0u8, 1u8), (255, 1), (255, 255), (0, 0), (92, 12)] {
        let (mut b, _) = Builder::new(0);
        let [a, c] = [x, y].map(|v| b.constant::<8>([v]));
        word::checked_sub(&mut b, a, c);
        assert_eq!(
            b.description().check(&b.generate(&[]).unwrap()).is_ok(),
            x >= y
        );
        for z in [x.wrapping_add(y), x.wrapping_sub(y), 123] {
            let check = |op: fn(&mut Builder, A8, A8, A8)| {
                let (mut b, _) = Builder::new(0);
                let [x, y, z] = [x, y, z].map(|v| b.constant::<8>([v]));
                op(&mut b, x, y, z);
                let w = b.generate(&[]).unwrap();
                assert!(w.w.is_empty());
                b.description().check(&w).is_ok()
            };
            assert_eq!(check(word::assert_add), x.checked_add(y) == Some(z));
            assert_eq!(check(word::assert_sub), x.checked_sub(y) == Some(z));
            assert_eq!(check(word::assert_wrapping_add), x.wrapping_add(y) == z);
            assert_eq!(check(word::assert_wrapping_sub), x.wrapping_sub(y) == z);
        }
    }
}
