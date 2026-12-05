use super::{BYTE, DESCRIPTOR, TILES, WALK, WORD};
use crate::dsl::{Builder, Word};
use crate::programs::aggregate::field::Definition;

pub(super) const BATCH: usize = 8;
const BYTES: usize = 23;
// The statement ends on a word boundary. The fixed header prefix is followed
// by the two dimension bytes and the encoded u64 descriptor count.
const LEADING: usize = (8 - (crate::verifier::shape::HEADER_DOMAIN.len() + 10) % 8) % 8;

pub(super) fn edges(count: usize) -> impl Iterator<Item = (usize, usize)> {
    let limit = count * BYTES;
    let mut begin = 0;
    std::iter::from_fn(move || {
        if begin == limit {
            return None;
        }
        let whole = count == BATCH && begin >= LEADING && begin + 8 <= limit;
        let end = begin + if whole { 8 } else { 1 };
        let edge = (begin, end);
        begin = end;
        Some(edge)
    })
}

#[cfg(any(test, feature = "prover"))]
pub(super) fn position(first: usize, offset: usize) -> u64 {
    TILES | (((first + offset / BYTES) as u64) << 16) | (offset % BYTES) as u64
}

pub(super) fn component(count: usize) -> Definition {
    assert!(count == 1 || count == BATCH);
    let inputs = 4 + 6 * count;
    let mut b = Builder::new(inputs);
    let [child, first, d, y] = std::array::from_fn(|i| b.input(i));
    let next = b.add32(first, Word::constant(count as u64));
    if count == BATCH {
        for bit in 0..BATCH.ilog2() {
            b.assert_bit_eq(first.bit(bit as u8), Word::constant(0).bit(0));
        }
    }
    b.receive(WALK, &[child, first, d, y]);
    b.send(WALK, &[child, next, d, y]);
    let mut fields = Vec::with_capacity(6 * count);
    let mut pos = 0;
    for i in 0..count {
        // Alignment makes the within-batch ordinal affine in the first ordinal.
        let index = b.xor(first, Word::constant(i as u64));
        let data: [Word; 6] = std::array::from_fn(|j| b.input(4 + 6 * i + j));
        for (&w, width) in data.iter().zip([1, 32, 8, 8, 64, 64]) {
            b.assert_unsigned(w, width);
            let end = pos + usize::from(width.div_ceil(8));
            fields.push((pos, end, w));
            pos = end;
        }
        b.send(DESCRIPTOR, &[&[child, index][..], &data, &[d, y]].concat());
    }
    let base = b.rotate_left(first, 16);
    let end = b.rotate_left(next, 16);
    let token = |b: &mut Builder, byte: usize| {
        if byte == count * BYTES {
            b.xor(end, Word::constant(TILES))
        } else {
            let offset = ((byte / BYTES) << 16) | (byte % BYTES);
            b.xor(base, Word::constant(TILES | offset as u64))
        }
    };
    let mut values = Vec::new();
    let mut from = token(&mut b, 0);
    for (start, end) in edges(count) {
        let mut value = Word::constant(0);
        for &(lo, hi, w) in &fields {
            let a = start.max(lo);
            let z = end.min(hi);
            if a < z {
                let part = b.slice(w, (8 * (a - lo)) as u8, (8 * (z - a)) as u8);
                let part = b.rotate_left(part, (8 * (a - start)) as u32);
                value = b.xor(value, part);
            }
        }
        let to = token(&mut b, end);
        b.send(
            if end - start == 8 { WORD } else { BYTE },
            &[child, from, to, value],
        );
        values.push(value);
        from = to;
    }
    Definition::word(None, inputs, values.len(), b.finish_permutation(&values))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{description::WordSource::Constant, dsl::Stage};

    #[test]
    fn packed_edges_match_canonical_bytes_across_descriptors_and_at_last_ordinal() {
        for (count, first) in [(1, u32::MAX - 1), (BATCH, u32::MAX - 15)] {
            let Definition::Word { body, .. } = component(count) else {
                unreachable!()
            };
            let compiled = body.compile(0, &[]).unwrap();
            let mut args = vec![9, u64::from(first), 28, 12];
            let mut expected = vec![];
            for i in 0..count {
                let view = (i % 2) as u8;
                let z = 0x89ab_cdef ^ i as u32;
                let local = 0x6745_2301_efcd_ab89 ^ i as u64;
                let src = 0xfedc_ba98_7654_3210 ^ i as u64;
                args.extend([view.into(), z.into(), 17, 23, local, src]);
                expected.push(view);
                expected.extend(z.to_le_bytes());
                expected.extend([17, 23]);
                expected.extend(local.to_le_bytes());
                expected.extend(src.to_le_bytes());
            }
            let Stage::Finished(run) = compiled.kernel.start(&args).unwrap() else {
                unreachable!()
            };
            let frame = &run.frames[0].1;
            let ports: Vec<_> = compiled
                .component
                .left
                .iter()
                .filter(|p| p[0] == Constant(BYTE) || p[0] == Constant(WORD))
                .collect();
            assert_eq!(ports.len(), run.outputs.len());
            for ((port, &value), (lo, hi)) in ports.iter().zip(&run.outputs).zip(edges(count)) {
                let mut bytes = [0; 8];
                bytes[..hi - lo].copy_from_slice(&expected[lo..hi]);
                assert_eq!(value, u64::from_le_bytes(bytes));
                assert_eq!(port[4].evaluate(frame), value);
                assert_eq!(port[2].evaluate(frame), position(first as usize, lo));
                assert_eq!(port[3].evaluate(frame), position(first as usize, hi));
                if hi - lo == 8 {
                    assert_eq!(
                        (lo + crate::verifier::shape::HEADER_DOMAIN.len() + 10) % 8,
                        0
                    );
                    assert_eq!(port[0], Constant(WORD));
                } else {
                    assert_eq!(port[0], Constant(BYTE));
                }
            }
        }
    }
}
