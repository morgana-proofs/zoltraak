use super::{BYTE, DESCRIPTOR, TILES, WALK, WORD};
use crate::dsl::typed::{Component, ComponentBuilder, Config, lower_component};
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

struct Descriptor {
    count: usize,
}

impl Component<64, Config> for Descriptor {
    fn input_word_count(&self) -> usize {
        4 + 6 * self.count
    }

    fn build<'scope>(&self, b: &mut impl ComponentBuilder<'scope, 64, Config>) {
        let count = self.count;
        let [child, first, d, y] = b.input_words::<4>();
        let [count_word] = b.constant_words([count as u64]);
        let [next] = b.add_words32([&first], [&count_word]);
        if count == BATCH {
            let [zero] = b.constant_bits([false]);
            for bit in 0..BATCH.ilog2() {
                let first_bit = b.word_bit(&first, bit as u8);
                b.assert_bits_equal(&[first_bit], &[zero]);
            }
        }
        b.receive_tagged(WALK, &[&child, &first, &d, &y]);
        b.send_tagged(WALK, &[&child, &next, &d, &y]);
        let mut fields = Vec::with_capacity(6 * count);
        let mut pos = 0;
        for i in 0..count {
            // Alignment makes the within-batch ordinal affine in the first ordinal.
            let [ordinal] = b.constant_words([i as u64]);
            let [index] = b.xor_words([&first], [&ordinal]);
            let data = b.input_words::<6>();
            for (word, width) in data.into_iter().zip([1u8, 32, 8, 8, 64, 64]) {
                b.assert_words_unsigned([&word], width);
                let end = pos + usize::from(width.div_ceil(8));
                fields.push((pos, end, word));
                pos = end;
            }
            b.send_tagged(DESCRIPTOR, &[&[&child, &index][..], &data.each_ref(), &[&d, &y]].concat());
        }
        let [base] = b.rotate_words_left([&first], 16);
        let [end] = b.rotate_words_left([&next], 16);
        let mut values = Vec::new();
        let mut from = token(b, count, &base, &end, 0);
        for (start, end_byte) in edges(count) {
            let [mut value] = b.constant_words([0]);
            for &(lo, hi, word) in &fields {
                let a = start.max(lo);
                let z = end_byte.min(hi);
                if a < z {
                    let [part] = b.slice_words([&word], (8 * (a - lo)) as u8, (8 * (z - a)) as u8);
                    let [part] = b.rotate_words_left([&part], (8 * (a - start)) as u32);
                    [value] = b.xor_words([&value], [&part]);
                }
            }
            let to = token(b, count, &base, &end, end_byte);
            b.send_tagged(
                if end_byte - start == 8 { WORD } else { BYTE },
                &[&child, &from, &to, &value],
            );
            values.push(value);
            from = to;
        }
        b.return_words(&values);
    }
}

fn token<'scope, B: ComponentBuilder<'scope, 64, Config>>(
    b: &mut B,
    count: usize,
    base: &B::WordCell,
    end: &B::WordCell,
    byte: usize,
) -> B::WordCell {
    let (word, offset) = if byte == count * BYTES {
        (end, 0)
    } else {
        (base, ((byte / BYTES) << 16) | (byte % BYTES))
    };
    let [tag] = b.constant_words([TILES | offset as u64]);
    let [result] = b.xor_words([word], [&tag]);
    result
}

pub(super) fn component(count: usize) -> Definition {
    assert!(count == 1 || count == BATCH);
    let descriptor = Descriptor { count };
    let body = lower_component(&descriptor).expect("valid descriptor component");
    Definition::word(None, descriptor.input_word_count(), edges(count).count(), body)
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
