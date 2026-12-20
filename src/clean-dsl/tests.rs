use super::*;
use crate::Error;
mod toolbox;

buffer_op! {
    fn split<const BITS: usize, const N: usize>(word: {BITS; N}) -> [8; N] {
        bytemuck::must_cast(word)
    }
}

buffer_op! {
    fn mix(a: [u8; 1], b: [u8; 1], bias: [u8; 1]) -> [u8; 1] {
        [a[0].rotate_left(3) ^ b[0] ^ bias[0]]
    }
}

buffer_op! {
    fn join<const BITS: usize, const N: usize>(parts: [8; N]) -> {BITS; N} {
        bytemuck::must_cast(parts)
    }
}

struct Mix;

impl Component<128> for Mix {
    fn build(&self, b: &mut Builder, input: V<128>) {
        let x = b.to_wtns(input);
        let bytes = b.affine((x,), split::<128, 16>());
        let mixed = std::array::from_fn(|i| {
            let bias = b.constant([0x5a + i as u8]);
            b.affine((bytes[i], bytes[(i + 1) % 16], bias), mix())
        });
        let y = b.affine((mixed,), join::<128, 16>());
        b.and(x, y);
    }
}

#[test]
fn split_transform_join_and_check() {
    let program = Mix.compile();
    let description = program.description();
    // One split, sixteen constants and maps, and one join.
    let maps: Vec<_> = description
        .instructions()
        .iter()
        .filter_map(|op| match op {
            Instruction::Affine(map) => Some(map),
            _ => None,
        })
        .collect();
    assert_eq!(maps.len(), 34);
    assert_eq!(maps[1].constant, [0x5a]);
    assert_eq!(maps[3].constant, [0x5b]);
    assert_eq!(maps[2].columns.len(), 24);
    assert_eq!(maps[2].columns[0], [8]);
    assert_eq!(maps[2].columns[8], [1]);

    for seed in 0..=255u8 {
        let x = std::array::from_fn(|i| seed.wrapping_add(17 * i as u8));
        let y: [u8; 16] =
            std::array::from_fn(|i| x[i].rotate_left(3) ^ x[(i + 1) % 16] ^ (0x5a + i as u8));
        let z: [u8; 16] = std::array::from_fn(|i| x[i] & y[i]);
        let witness = program.generate(x);
        assert_eq!(witness.w, [x, z].concat());
        assert_eq!(witness.a_prime, x);
        assert_eq!(witness.b_prime, y);
        assert_eq!(witness.c_prime, z);
        description.check(&witness).unwrap();
    }
}

buffer_op! {
    fn mask() -> [u8; 1] { [0x0f] }
}

buffer_op! {
    fn increment(x: [u8; 1]) -> [u8; 1] { [x[0].wrapping_add(1)] }
}

buffer_op! {
    fn low(t: [u8; 1], m: [u8; 1]) -> [u8; 1] { [t[0].wrapping_sub(1) & m[0]] }
}

struct AdviceChain;

impl Component<8> for AdviceChain {
    fn build(&self, b: &mut Builder, input: V<8>) {
        let x = b.to_wtns(input);
        let mask = b.affine((), mask());
        let temp = b.static_advice((input,), increment());
        let low = b.static_advice((temp, mask), low());
        let result = b.to_wtns(low);
        b.assert_and(x, mask, result);
    }
}

#[test]
fn advice_temporaries_stay_out_of_the_witness() {
    let description = AdviceChain.description();
    let witness = AdviceChain.generate([0xff]);
    assert_eq!(witness.w, [0xffu64, 0x0f].map(u64::to_le_bytes).concat());
    assert_eq!(description.instructions().len(), 4);
    description.check(&witness).unwrap();
}

#[test]
fn rejects_a_consistently_reported_wrong_product() {
    let mut witness = AdviceChain.generate([0x42]);
    witness.w[8] ^= 1;
    witness.c_prime[0] ^= 1;
    assert!(matches!(
        AdviceChain.description().check(&witness),
        Err(Error::Statement("unsatisfied AND constraint"))
    ));
}

#[test]
fn rejects_bad_operand_and_malformed_buffers() {
    let description = Mix.description();
    let mut witness = Mix.generate([0x12; 16]);
    witness.b_prime[8] ^= 1;
    assert!(description.check(&witness).is_err());
    witness.b_prime[8] ^= 1;
    witness.a_prime.push(0);
    assert!(description.check(&witness).is_err());
    witness.a_prime.pop();
    witness.w.pop();
    assert!(description.check(&witness).is_err());
}

buffer_op! {
    fn rearrange(x: [u8; 2], y: [u8; 1]) -> ([u8; 1], [u8; 2]) {
        ([x[1]], [x[0] ^ y[0], x[1]])
    }
}

struct Heterogeneous;

impl Component<16> for Heterogeneous {
    fn build(&self, b: &mut Builder, input: V<16>) {
        let x = b.to_wtns(input);
        let byte = b.constant([0x56]);
        let op = rearrange();
        let (a, y) = b.affine((x, byte), op);
        let (tmp, z) = b.static_advice((input, byte), op);
        let c = b.to_wtns(tmp);
        let d = b.to_wtns(z);
        b.assert_and(a, a, c);
        b.assert_and(y, y, d);
    }
}

struct Partitioned;

impl Component<256> for Partitioned {
    fn build(&self, b: &mut Builder, input: V256) {
        let word = b.to_wtns(input);
        let (lo, mid, hi) = split_witness!(b, word, [64, 64, 128]);
        let swapped = join_terminal!(b, [64 => mid, 64 => lo, 128 => hi]);
        b.assert_and(swapped, swapped, swapped);
    }
}

#[test]
fn length_lists_expand_to_binary_operations() {
    struct Manual;
    impl Component<256> for Manual {
        fn build(&self, b: &mut Builder, input: V256) {
            let word = b.to_wtns(input);
            let (low, hi): (W128, W128) = b.split_witness(word);
            let (lo, mid): (W64, W64) = b.split_witness(low);
            let swapped: T128 = b.join_terminal(mid, lo);
            let result: T256 = b.join_terminal(swapped, hi);
            b.assert_and(result, result, result);
        }
    }

    let program = Partitioned.compile();
    assert_eq!(program.emit_rust().unwrap(), Manual.emit_rust().unwrap());
    let input: [u8; 32] = std::array::from_fn(|i| i as u8);
    let witness = program.generate(input);
    assert_eq!(witness.w, input);
    assert_eq!(
        witness.a_prime,
        [&input[8..16], &input[..8], &input[16..]].concat()
    );
    let description = program.description();
    description.check(&witness).unwrap();
    use Instruction::*;
    assert!(matches!(
        description.instructions(),
        [
            NewWitness { bits: 256, .. },
            SplitWitness { bits: 256, .. },
            SplitWitness { bits: 128, .. },
            JoinTerminal { bits: 128, .. },
            JoinTerminal { bits: 256, .. },
            AssertAnd { bits: 256, .. },
        ]
    ));
}

#[test]
fn default_storage_preserves_logical_width() -> crate::Result<()> {
    for bytes in 1..=16 {
        let (mut b, input) = Builder::new(bytes * 8);
        let word = b.new_witness(bytes * 8, input)?;
        assert_eq!(word.bytes(), bytes);
        b.try_assert_and(word, word, word)?;
        let input = vec![0xa5; bytes];
        let mut witness = b.generate(&input)?;
        let mut stored = input.clone();
        stored.resize(bytes.max(8), 0);
        assert_eq!(witness.w, stored);
        for channel in [&witness.a_prime, &witness.b_prime, &witness.c_prime] {
            assert_eq!(channel, &stored);
        }
        let description = b.description();
        description.check(&witness)?;
        witness.w.pop();
        assert!(description.check(&witness).is_err());
    }
    Ok(())
}

#[test]
fn target_padding_is_zero_and_shared_across_all_channels() {
    let description = Heterogeneous.description();
    let mut witness = Heterogeneous.generate([0x34, 0x78]);
    // Each AND occupies one word.
    for channel in [&witness.a_prime, &witness.b_prime, &witness.c_prime] {
        assert_eq!(*channel, [0x78u64, 0x7862].map(u64::to_le_bytes).concat());
    }
    description.check(&witness).unwrap();
    witness.a_prime[1] = 1;
    assert!(description.check(&witness).is_err());
}

struct MixedTargets;

impl Component<128> for MixedTargets {
    fn build(&self, b: &mut Builder, input: V128) {
        let x = b.to_wtns(input);
        let one = b.constant(crate::E::ONE.to_bytes());
        let short: Tgt<48> = b.constant([1, 2, 3, 4, 5, 6]).into();
        b.send(short);
        b.assert_f128_mult(one, x, x);
        b.receive(x);
        b.assert_and(x, x, x);
        b.send(x);
        b.receive(short);
        b.assert_f128_mult(x, one, x);
    }
}

#[test]
fn field_bit_and_port_channels_are_independent() {
    let program = MixedTargets.compile();
    let description = program.description();
    let x = [0x42; 16];
    let mut w = program.generate(x);
    let one = crate::E::ONE.to_bytes();
    assert_eq!(w.w, x);
    assert_eq!(w.a, [one, x].concat());
    assert_eq!(w.b, [x, one].concat());
    assert_eq!(w.c, [x, x].concat());
    assert_eq!(w.a_prime, x);
    let sends: Vec<_> = description
        .instructions()
        .iter()
        .filter_map(|op| match op {
            Instruction::Port {
                direction: Direction::Send,
                bits,
                slot,
                ..
            } => Some((*bits, description.layout.parts(*slot)[0].offset)),
            _ => None,
        })
        .collect();
    assert_eq!(sends, [(48, 128), (128, 0)]);
    assert_eq!(w.l, w.r);
    assert_eq!(w.r, [&x[..], &[1, 2, 3, 4, 5, 6, 0, 0]].concat());
    description.check(&w).unwrap();

    w.l[0] ^= 1;
    assert!(description.check(&w).is_err());
    w.l[0] ^= 1;
    w.r[23] = 1;
    assert!(description.check(&w).is_err());
    w.r[23] = 0;
    w.c[16] ^= 1;
    assert!(description.check(&w).is_err());
    w.c[16] ^= 1;
    w.b.push(0);
    assert!(description.check(&w).is_err());
    w.b.pop();
    w.a.pop();
    assert!(description.check(&w).is_err());
}

#[test]
fn dynamic_targets_validate_before_recording() -> crate::Result<()> {
    let (mut b, input) = Builder::new(128);
    let x = b.try_to_wtns(input)?;
    let one = b.try_constant(128, &crate::E::ONE.to_bytes())?;
    let short = b.try_constant(64, &[1; 8])?;
    let (mut other, _) = Builder::new(128);
    let foreign = other.constant::<128>([0; 16]);
    let before = b.emit_rust()?;
    assert!(b.try_assert_f128_mult(x, one, short).is_err());
    assert!(b.try_assert_f128_mult(foreign, x, x).is_err());
    assert!(b.try_send(foreign).is_err());
    assert!(b.try_receive(foreign).is_err());
    assert_eq!(before, b.emit_rust()?);
    b.try_assert_f128_mult(x, one, x)?;
    b.try_send(x)?;
    b.try_receive(short)?;
    b.description().check(&b.generate(&[7; 16])?)
}

#[test]
fn build_time_partitions_use_the_same_graph() -> crate::Result<()> {
    fn swap(bytes: usize, bits: &[usize]) -> crate::Result<Builder> {
        let (mut b, input) = Builder::new(bytes * 8);
        let word = b.try_to_wtns(input)?;
        let mut parts: Vec<Wire<Source>> = b.split_parts(word, bits)?;
        parts.swap(0, 1);
        let terminals: Vec<_> = parts.into_iter().map(TerminalId::from).collect();
        let t = b.join_parts(&terminals)?;
        b.try_assert_and(t, t, t)?;
        Ok(b)
    }

    for bytes in [4, 8, 32, 64] {
        let b = swap(bytes, &[bytes * 2, bytes * 2, bytes * 4])?;
        let input: Vec<_> = (0..bytes as u8).collect();
        let mut expected = input.clone();
        expected[..bytes / 2].rotate_left(bytes / 4);
        let witness = b.generate(&input)?;
        expected.resize(bytes.max(8), 0);
        assert_eq!(&witness.w[..bytes], input);
        assert_eq!(witness.a_prime, expected);
        b.description().check(&witness)?;
        assert!(b.generate(&input[1..]).is_err());
    }
    assert_eq!(
        swap(32, &[64, 64, 128])?.emit_rust()?,
        Partitioned.emit_rust()?
    );
    Ok(())
}

#[test]
fn build_time_wires_check_buffer_signatures_and_convert_to_typed() -> crate::Result<()> {
    let (mut b, input) = Builder::new(16);
    let w = b.try_to_wtns(input)?;
    let byte = b.try_constant(8, &[0x56])?;
    let op = rearrange();
    assert!(b.try_affine(&[byte, w.into()], op).is_err());
    assert!(b.try_static_advice(&[input], op).is_err());
    assert!(
        b.try_static_advice(&[input, byte.into(), input], op)
            .is_err()
    );
    let expr = b.try_affine(&[w.into(), byte], op)?;
    let advice = b.try_static_advice(&[input, byte.into()], op)?;
    assert!(A16::try_from(expr[0]).is_err());
    let a: A8 = expr[0].try_into()?;
    let c = b.to_wtns(advice[0].typed::<8>()?);
    let d = b.try_to_wtns(advice[1])?;
    b.assert_and(a, a, c);
    b.try_assert_and(expr[1], expr[1], d)?;
    assert_eq!(b.emit_rust()?, Heterogeneous.emit_rust()?);
    let witness = b.generate(&[13, 42])?;
    assert_eq!(witness, Heterogeneous.generate([13, 42]));
    b.description().check(&witness)
}

#[test]
fn invalid_dynamic_widths_leave_no_partial_steps() -> crate::Result<()> {
    let (mut b, input) = Builder::new(32);
    let word = b.try_to_wtns(input)?;
    let half = b.constant::<16>([1, 2]);
    let byte = b.constant::<8>([1]);
    let before = b.emit_rust()?;
    assert!(b.split_parts(word, &[8, 16, 8]).is_err());
    assert!(b.split_parts(word, &[8, 8]).is_err());
    assert!(
        b.join_parts(&[byte.into(), byte.into(), word.into()])
            .is_err()
    );
    assert!(b.try_join_terminal(half, byte).is_err());
    assert!(b.try_assert_and(word, word, byte).is_err());
    assert!(b.try_and(byte, half).is_err());
    assert_eq!(before, b.emit_rust()?);
    let result = b.try_and(word, word)?;
    assert_eq!(result.bytes(), 4);
    b.description().check(&b.generate(&[1, 2, 3, 4])?)
}

#[test]
fn nested_wire_conversions_preserve_order_and_mixed_roles() {
    struct Swap;
    impl Component<16> for Swap {
        fn build(&self, b: &mut Builder, input: V16) {
            let word = b.to_wtns(input);
            let (lo, hi) = split_witness!(b, word, [8, 8]);
            let swapped = b.static_advice(([hi, lo],), join::<16, 2>());
            let w = b.to_wtns(swapped);
            let a = b.affine(([hi, lo],), join::<16, 2>());
            let t: T16 = b.join_terminal(hi, lo);
            b.assert_and(w, a, t);
        }
    }
    let program = Swap.compile();
    let witness = program.generate([1, 2]);
    assert_eq!(witness.w, [0x201u64, 0x102].map(u64::to_le_bytes).concat());
    assert_eq!(witness.c_prime, 0x102u64.to_le_bytes());
    program.description().check(&witness).unwrap();
}

#[test]
fn allocation_checks_the_logical_bit_count() {
    struct Widths;
    impl Component<64> for Widths {
        fn build(&self, b: &mut Builder, input: V64) {
            for bits in [0, 48, 63, 65, usize::MAX] {
                assert!(b.new_witness(bits, input).is_err());
            }
            let id = b.new_witness(64, input).unwrap();
            assert!(W32::try_from(id).is_err());
            let x = W64::try_from(id).unwrap();
            buffer_op! { fn slice(x: [u8; 8]) -> [u8; 3] { [x[1], x[2], x[3]] } }
            let part = b.affine((x,), slice());
            assert!(b.new_witness(64, part).is_err());
            let y: Src<24> = b.new_witness(24, part).unwrap().typed().unwrap();
            b.assert_and(part, part, y);
        }
    }
    let w = Widths.generate([1, 2, 3, 4, 5, 6, 7, 8]);
    assert_eq!(w.w, [1, 2, 3, 4, 5, 6, 7, 8, 2, 3, 4, 0, 0, 0, 0, 0]);
    assert_eq!(w.a_prime, 0x40302u64.to_le_bytes());
    Widths.description().check(&w).unwrap();
}

#[test]
#[should_panic(expected = "wire belongs to a different component build")]
fn handles_are_local_to_a_build() {
    use std::cell::Cell;
    struct Saved(Cell<Option<(V64, W64)>>);
    impl Component<64> for Saved {
        fn build(&self, b: &mut Builder, input: V64) {
            let word = b.to_wtns(input);
            if let Some((old_input, old_word)) = self.0.replace(Some((input, word))) {
                assert!(b.new_witness(64, old_input).is_err());
                let _ = split_witness!(b, old_word, [32, 32]);
            }
        }
    }
    let c = Saved(Cell::new(None));
    c.compile();
    c.compile();
}

struct Majority;

impl Component<8> for Majority {
    fn build(&self, b: &mut Builder, input: Val<8>) {
        let x = b.to_wtns(input);
        let y = b.constant::<8>([0xcc]);
        let z = b.constant::<8>([0xf0]);
        let result = helpers::u8::maj3(b, x, y, z);
        b.send(result);
    }
}

#[test]
fn majority_truth_table() {
    // The eight bit positions enumerate all triples of input bits.
    let w = Majority.generate([0xaa]);
    assert_eq!(w.l[0], 0xe8);
    assert_eq!(w.w.len(), 16);
    assert_eq!(w.a_prime.len(), 8);
    Majority.description().check(&w).unwrap();

    let (mut b, claimed) = Builder::new(8);
    let [x, y, z] = [0xaa, 0xcc, 0xf0].map(|v| b.constant::<8>([v]));
    let claimed = b.to_wtns(claimed.typed::<8>().unwrap());
    helpers::u8::assert_maj3(&mut b, x, y, z, claimed);
    let d = b.description();
    assert_eq!(d.layout.bits[0], 64);
    for value in 0..=255 {
        let w = b.generate(&[value]).unwrap();
        assert_eq!(d.check(&w).is_ok(), value == 0xe8);
    }
}

#[test]
fn untyped_majority_checks_widths() -> crate::Result<()> {
    let (mut b, input) = Builder::new(13);
    let x = b.try_to_wtns(input)?;
    let y = b.try_constant(13, &[0xff, 0x1f])?;
    let z = b.try_constant(13, &[0, 0])?;
    let short = b.try_constant(12, &[0, 0])?;
    let before = b.emit_rust()?;
    assert!(maj3!(b, 13, x, y, short).is_err());
    assert!(assert_maj3!(b, 13, x, y, z, short).is_err());
    assert_eq!(before, b.emit_rust()?);
    let result = maj3!(b, 13, x, y, z)?;
    assert_maj3!(b, 13, y, z, result, x)?;
    b.try_send(result)?;
    let w = b.generate(&[0x81, 0xff])?;
    assert_eq!(&w.l[..2], &[0x81, 0x1f]);
    b.description().check(&w)
}

struct Shift64(u64);

impl Component<6> for Shift64 {
    fn build(&self, b: &mut Builder, input: Val<6>) {
        let x = b.constant::<64>(self.0.to_le_bytes());
        let y = b.to_wtns(input);
        let result = helpers::lsh64(b, x, y);
        b.send(result);
    }
}

#[test]
fn shift_by_every_six_bit_count() {
    for x in [0u64, 1, 0x8123_4567_89ab_cdef, u64::MAX] {
        let program = Shift64(x).compile();
        let d = program.description();
        for shift in 0..64 {
            let w = program.generate([shift]);
            d.check(&w).unwrap();
            assert_eq!(&w.a[..8], &(x & (u64::MAX >> shift)).to_le_bytes());
            assert_eq!(&w.b[..8], &(1u64 << shift).to_le_bytes());
            assert_eq!(w.l, (x << shift).to_le_bytes());
        }
    }
}

#[test]
fn shift_rejects_every_single_mask_bit_error() {
    // With x = 0 the field product is zero for every mask. Only the six
    // majority relations can distinguish correct masks from incorrect ones.
    let program = Shift64(0).compile();
    let d = program.description();
    let plan = d.vspark();
    let masks: Vec<_> = d
        .instructions()
        .iter()
        .filter_map(|op| match op {
            Instruction::NewWitness { slot, bits, .. } => {
                Some((d.layout.parts(*slot)[0].offset, *bits))
            }
            _ => None,
        })
        .skip(1)
        .take(6)
        .collect();
    assert_eq!(
        masks.iter().map(|&(_, n)| n).collect::<Vec<_>>(),
        [64, 32, 16, 8, 4, 2]
    );
    for count in [0, 0b101010, 63] {
        let mut w = program.generate([count]);
        d.check(&w).unwrap();
        for &(offset, bits) in &masks {
            for i in offset..offset + bits {
                w.w[i / 8] ^= 1 << (i % 8);
                [w.a, w.b, w.c, w.a_prime, w.b_prime, w.c_prime, w.l, w.r] =
                    matrix_outputs(&plan, &w.w);
                assert!(matches!(
                    d.check(&w),
                    Err(Error::Statement("unsatisfied AND constraint"))
                ));
                w.w[i / 8] ^= 1 << (i % 8);
            }
        }
    }
}

struct BaseProduct;

impl Component<128> for BaseProduct {
    fn build(&self, b: &mut Builder, input: Val<128>) {
        let row = b.to_wtns(input);
        let (x, claimed) = split_witness!(b, row, [64, 64]);
        let y = helpers::gf64::mul_add_const::<0x8000_0000_0000_0003, 1>(b, x);
        helpers::gf64::assert_mul(b, x, y, claimed);
        let scaled = helpers::gf64::mul_const::<2>(b, x);
        b.send(scaled);
    }
}

fn base_product_input(x: crate::K) -> [u8; 16] {
    use crate::K;
    let y = K(0x8000_0000_0000_0003) * x + K::ONE;
    bytemuck::must_cast([x.to_bytes(), (x * y).to_bytes()])
}

#[test]
fn base_product_uses_existing_words() {
    use crate::{E, K};
    let program = BaseProduct.compile();
    let d = program.description();
    let plan = d.vspark();
    assert!(plan.matrices.contains(&Matrix::MulPower(63)));
    for x in [K::ZERO, K::ONE, K(1 << 63), K(u64::MAX)] {
        let mut input = base_product_input(x);
        let w = program.generate(input);
        assert_eq!(w.w, input);
        assert_eq!(w.a, E::from(x).to_bytes());
        assert_eq!(
            w.b,
            E::from(K(0x8000_0000_0000_0003) * x + K::ONE).to_bytes()
        );
        assert_eq!(w.l, (K(2) * x).to_bytes());
        d.check(&w).unwrap();
        check_matrices(&plan, &w);

        input[8] ^= 1;
        assert!(matches!(
            d.check(&program.generate(input)),
            Err(Error::Statement("unsatisfied F128 multiplication"))
        ));
    }
}

#[test]
fn emitted_witness_matches_native() {
    use std::{env, fs, process, process::Command};

    struct Wide;
    impl Component<65> for Wide {
        fn build(&self, b: &mut Builder, input: Val<65>) {
            let a = b.to_wtns(input);
            let b2 = b.to_wtns(input);
            b.send(a);
            b.send(b2);
        }
    }
    assert_eq!(
        Wide.generate([0xff; 9]).w,
        [&[0xffu8; 16][..], &[3]].concat()
    );

    struct Flags;
    impl Component<9> for Flags {
        fn build(&self, b: &mut Builder, input: Val<9>) {
            buffer_op! { fn parts(x: 9) -> (1, 8) { ([x[1]], [x[0]]) } }
            let (flag, byte) = b.static_advice((input,), parts());
            let flag = b.to_wtns(flag);
            let byte = b.to_wtns(byte);
            let (a, b1, c, d) = split_witness!(b, byte, [1, 1, 2, 4]);
            let swapped = join_terminal!(b, [1 => b1, 1 => a, 2 => c, 4 => d]);
            b.send(flag);
            b.send(swapped);
        }
    }
    let mut flags = Flags.generate([0x81, 0xff]);
    assert_eq!(flags.w, [1u64, 0x81].map(u64::to_le_bytes).concat());
    assert_eq!(flags.l, [1u64, 0x82].map(u64::to_le_bytes).concat());
    flags.l[1] |= 2;
    assert!(Flags.description().check(&flags).is_err());

    struct EmptyOutput;
    impl Component<8> for EmptyOutput {
        fn build(&self, b: &mut Builder, input: V<8>) {
            buffer_op! { fn pad(x: [u8; 1]) -> ([u8; 0], [u8; 1]) { ([], x) } }
            let (empty, x) = b.static_advice((input,), pad());
            assert!(b.new_witness(0, empty).is_err());
            b.to_wtns(x);
        }
    }

    struct MixedAdd;
    impl Component<13> for MixedAdd {
        fn build(&self, b: &mut Builder, input: Val<13>) {
            let x = b.to_wtns(input);
            let one = b.constant::<13>([1, 0]);
            let sum = checked_add!(b, 13, x, one).unwrap();
            let doubled = wrapping_add!(b, 13, sum, sum).unwrap();
            b.try_send(doubled).unwrap();
            let byte = b.constant::<8>([0xff]);
            let low = helpers::u8::wrapping_add(b, byte, byte);
            b.send(low);
        }
    }
    assert_eq!(
        MixedAdd.generate([0xfe, 0x1f]).l,
        [0x1ffeu64, 0xfe].map(u64::to_le_bytes).concat()
    );

    fn example<const N: usize, const B: usize>(c: impl Component<N>, input: [u8; B]) -> String {
        let w = c.generate(input);
        let d = c.description();
        d.check(&w).unwrap();
        check_matrices(&d.vspark(), &w);
        let code = c.emit_rust().unwrap();
        let expected = w.into_buffers().map(|v| format!("&{v:?}")).join(", ");
        format!(
            r#"{code}
pub fn check() {{
    let expected: [&[u8]; 9] = [{expected}];
    let mut out = witness({input:?});
    assert_eq!(out.as_buffers(), expected);
    assert_eq!(std::mem::size_of::<WitnessBuffers>(), expected.iter().map(|s| s.len()).sum::<usize>());
    for i in 0..9 {{
        assert_eq!(&out[i], expected[i]);
    }}
    // Start with dirty storage to check padding in short and partial words.
    out.w.fill(0xff);
    out.a.fill(0xff);
    out.b.fill(0xff);
    out.c.fill(0xff);
    out.a_prime.fill(0xff);
    out.b_prime.fill(0xff);
    out.c_prime.fill(0xff);
    out.l.fill(0xff);
    out.r.fill(0xff);
    witness_into({input:?}, &mut out);
    assert_eq!(out.as_buffers(), expected);
}}"#
        )
    }
    let cases = [
        example(
            usage_examples::Pairs::Packed,
            std::array::from_fn::<_, 16, _>(|i| i as u8),
        ),
        example(
            usage_examples::Pairs::Separate,
            std::array::from_fn::<_, 16, _>(|i| i as u8),
        ),
        example(usage_examples::Repeated, 1u64.to_le_bytes()),
        example(usage_examples::Parity, [0xf4]),
        example(usage_examples::LimbAddition, [0xff; 16]),
        example(Majority, [0xaa]),
        example(Shift64(0x8123_4567_89ab_cdef), [37]),
        example(toolbox::Mul21, [0xff; 6]),
        example(toolbox::WordOps, [0xff; 16]),
        example(BaseProduct, base_product_input(crate::K(u64::MAX))),
        example(MixedAdd, [0xfe, 0x1f]),
        example(Wide, [0xab; 9]),
        example(Flags, [0x81, 0xff]),
        example(Mix, std::array::from_fn::<_, 16, _>(|i| i as u8 * 13)),
        example(AdviceChain, [0xf1]),
        example(Heterogeneous, [0x34, 0x78]),
        example(EmptyOutput, [7]),
        example(Partitioned, std::array::from_fn::<_, 32, _>(|i| i as u8)),
        example(
            usage_examples::IntegerAddition,
            std::array::from_fn::<_, 32, _>(|i| i as u8),
        ),
        example(usage_examples::IntegerAddition48, [0xff; 12]),
        example(MixedTargets, [0x42; 16]),
        example(
            usage_examples::FieldProduct,
            bytemuck::must_cast::<_, [u8; 48]>([
                crate::E::new(0, 1).to_bytes(),
                crate::E::new(0, 1).to_bytes(),
                crate::E::new(1, 2).to_bytes(),
            ]),
        ),
    ];
    // Count only the standalone, single-threaded generated code. The builder
    // and interpreter running in the parent test process have their own storage.
    let mut code = String::from(
        r#"
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

static ALLOCATIONS: AtomicUsize = AtomicUsize::new(0);
struct CountingAllocator;
#[global_allocator]
static ALLOCATOR: CountingAllocator = CountingAllocator;

// SAFETY: Forward all requests unchanged to the same system allocator.
unsafe impl GlobalAlloc for CountingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOCATIONS.fetch_add(1, Relaxed);
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }
}
fn main() {
"#,
    );
    for (i, case) in cases.iter().enumerate() {
        code.push_str(&format!(
            "mod case{i} {{ {case} }}
            let before = ALLOCATIONS.load(Relaxed);
            case{i}::check();
            assert_eq!(ALLOCATIONS.load(Relaxed), before, \"case {i} allocated\");\n"
        ));
    }
    code.push('}');
    let dir = env::temp_dir().join(format!("rcs-emitted-{}", process::id()));
    fs::create_dir(&dir).unwrap();
    fs::create_dir(dir.join("src")).unwrap();
    fs::write(dir.join("src/main.rs"), code).unwrap();
    fs::write(
        dir.join("Cargo.toml"),
        concat!(
            r#"
        [package]
        name = "emitted-witness"
        version = "0.0.0"
        edition = "2024"
        [dependencies]
        bitvec = "1.1.1"
        bytemuck = { version = "1", features = ["must_cast", "min_const_generics"] }
        zoltraak-witness-runtime = { path = ""#,
            env!("CARGO_MANIFEST_DIR"),
            r#"/witness-runtime", features = ["field"] }
    "#
        ),
    )
    .unwrap();
    let run = Command::new(env!("CARGO"))
        .args(["run", "--offline", "--quiet", "--manifest-path"])
        .arg(dir.join("Cargo.toml"))
        .arg("--target-dir")
        .arg(dir.join("target"))
        .output()
        .unwrap();
    fs::remove_dir_all(dir).unwrap();
    assert!(
        run.status.success(),
        "{}",
        String::from_utf8_lossy(&run.stderr)
    );
}

#[test]
fn conflicting_operation_names_are_rejected() {
    struct Conflict;
    impl Component<8> for Conflict {
        fn build(&self, b: &mut Builder, _: V<8>) {
            buffer_op! { fn mask() -> [u8; 1] { [0xff] } }
            b.static_advice((), super::tests::mask());
            b.affine((), mask());
        }
    }
    assert!(matches!(Conflict.emit_rust(), Err(Error::Description(_))));
}

fn matrix_outputs(plan: &VSpark, witness: &[u8]) -> [Vec<u8>; 8] {
    use crate::K;
    use bitvec::field::BitField;
    use bitvec::prelude::*;
    type Bits = BitSlice<u8, Lsb0>;
    fn apply(plan: &VSpark, terms: &[Term], input: &Bits, out: &mut Bits) {
        for term in terms {
            let x = &input[term.source..];
            let y = &mut out[term.target..];
            let (n, v) = match &plan.matrices[term.matrix] {
                Matrix::MulPower(i) => (64, (K(1 << i) * K(x[..64].load_le())).0),
                Matrix::Binary { rows, columns } => (
                    *rows,
                    x[..columns.len()]
                        .iter_ones()
                        .fold(0, |v, i| v ^ columns[i]),
                ),
                Matrix::Sum { terms, .. } => {
                    apply(plan, terms, x, y);
                    continue;
                }
            };
            let value = y[..n].load_le::<u64>() ^ v;
            y[..n].store_le(value);
        }
    }
    plan.targets.each_ref().map(|target| {
        let mut out = target.constant.clone();
        apply(
            plan,
            &target.terms,
            witness.view_bits(),
            out.view_bits_mut(),
        );
        out
    })
}

fn check_matrices(plan: &VSpark, w: &Witness) {
    let channels = [
        &w.a, &w.b, &w.c, &w.a_prime, &w.b_prime, &w.c_prime, &w.l, &w.r,
    ];
    assert_eq!(matrix_outputs(plan, &w.w).each_ref(), channels);
}

#[test]
fn constant_field_blocks_and_near_miss() {
    buffer_op! {
        fn scale(x: 128) -> 128 {
            (crate::extension_from_bytes(&x) * crate::E::new(3, 5)).to_bytes()
        }
    }
    buffer_op! {
        fn shift(x: 64) -> 64 { (u64::from_le_bytes(x) << 1).to_le_bytes() }
    }
    let (mut b, input) = Builder::new(128);
    let x = b.to_wtns(input.typed::<128>().unwrap());
    let y = b.affine((x,), scale());
    b.send(y);
    let (lo, _): (W64, W64) = b.split_witness(x);
    let z = b.affine((lo,), shift());
    b.receive(z);
    let plan = b.description().vspark();
    assert_eq!(
        plan.matrices
            .iter()
            .filter(|m| matches!(m, Matrix::MulPower(_)))
            .count(),
        4
    );
    // Only the shift falls back to a literal 64 by 64 matrix.
    let mut binary = plan.matrices.iter().filter_map(|m| match m {
        Matrix::Binary { columns, .. } => Some(columns),
        _ => None,
    });
    let shift = binary.next().unwrap();
    assert_eq!((shift[0], shift[62], shift[63]), (2, 1 << 63, 0));
    assert!(binary.next().is_none());
    for i in 0..128 {
        check_matrices(&plan, &b.generate(&(1u128 << i).to_le_bytes()).unwrap());
    }
}
