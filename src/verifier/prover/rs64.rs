//! Prover kernels for the Reed-Solomon packing of 64 instances.
use super::*;
use crate::verifier::rs64::{INNER, LOW, MESSAGE, bytes, inner};
use std::sync::OnceLock;

#[cfg(all(feature = "rs64-gfni", target_arch = "x86_64"))]
mod gfni;

struct Tables {
    /// Byte products in GF(2^8).
    #[cfg(test)]
    mul: Vec<u8>,
    /// GFNI only needs the 256 extensions for byte zero. The reference
    /// implementation keeps all eight positions.
    #[cfg(any(test, all(feature = "rs64-gfni", target_arch = "x86_64")))]
    extend: Vec<[u8; 64]>,
    /// The same values sliced: bit `x` of plane `b` is bit `b` of the value at point `x`.
    planes: Vec<[u64; 8]>,
    /// `unit[i][x]`: the value at point `x` of L of the basis polynomial of instance `i`.
    unit: Vec<F128>,
    /// Reduction of the high seven bits of a 15-bit polynomial in `u`.
    #[cfg(test)]
    reduce: [u8; 128],
    /// `convert[j][v]`: the field element `y^j` times the byte `v`.
    convert: Vec<F128>,
}

fn tables() -> &'static Tables {
    static TABLES: OnceLock<Tables> = OnceLock::new();
    TABLES.get_or_init(|| {
        let field = bytes();
        let byte = |x: u64| field.iter().position(|&v| v == x).unwrap() as u8;
        let product = |a: u64, b: u64| (crate::K(a) * crate::K(b)).0;
        let mut mul = vec![0u8; 1 << 16];
        for a in 0..256 {
            for b in a..256 {
                let v = byte(product(field[a], field[b]));
                mul[a << 8 | b] = v;
                mul[b << 8 | a] = v;
            }
        }
        let inverse = |a: u8| {
            (1..=255u8)
                .find(|&b| mul[(a as usize) << 8 | b as usize] == 1)
                .unwrap()
        };
        // L_i(x) = V(x) / (c (x + s_i)) with V the vanishing polynomial of S and c its derivative.
        let m = |a: u8, b: u8| mul[(a as usize) << 8 | b as usize];
        let c = (1..64u8).fold(1, &m);
        let mut unit = [[0u8; 64]; 64];
        for j in 0..64u8 {
            let x = 64 + j;
            let v = (0..64u8).fold(1, |v, s| m(v, x ^ s));
            for i in 0..64u8 {
                unit[i as usize][j as usize] = m(v, inverse(m(c, x ^ i)));
            }
        }
        let mut extend = vec![[0u8; 64]; 8 << 8];
        for k in 0..8 {
            for v in 1..256usize {
                let bit = v.trailing_zeros() as usize;
                let mut row = extend[k << 8 | (v & (v - 1))];
                for (d, s) in row.iter_mut().zip(&unit[8 * k + bit]) {
                    *d ^= s;
                }
                extend[k << 8 | v] = row;
            }
        }
        let planes = extend
            .iter()
            .map(|row| {
                std::array::from_fn(|b| {
                    row.iter()
                        .enumerate()
                        .fold(0, |p, (x, v)| p | u64::from(v >> b & 1) << x)
                })
            })
            .collect();
        let unit = unit
            .iter()
            .flatten()
            .map(|&v| F128::new(field[v as usize], 0))
            .collect();
        #[cfg(test)]
        let reduce = std::array::from_fn(|hi| {
            // u^8 = u^4 + u^3 + u + 1, applied from the top bit down.
            let mut v = (hi as u32) << 8;
            for bit in (8..15).rev() {
                if v >> bit & 1 == 1 {
                    v ^= 0x11b << (bit - 8);
                }
            }
            v as u8
        });
        let weights = inner();
        let mut convert = vec![F128::ZERO; 16 << 8];
        for j in 0..16 {
            for v in 1..256usize {
                let bit = v.trailing_zeros() as usize;
                convert[j << 8 | v] =
                    convert[j << 8 | (v & (v - 1))] + native(weights[bit + 8 * j]);
            }
        }
        Tables {
            #[cfg(test)]
            mul,
            #[cfg(test)]
            extend,
            #[cfg(all(not(test), feature = "rs64-gfni", target_arch = "x86_64"))]
            extend: extend[..256].to_vec(),
            planes,
            unit,
            #[cfg(test)]
            reduce,
            convert,
        }
    })
}

/// The values on L of the polynomial with the bits of `word` on S.
#[cfg(test)]
fn extend(t: &Tables, word: u64) -> [u8; 64] {
    let mut out = [0u8; 64];
    for k in 0..8 {
        let row = &t.extend[k << 8 | (word >> (8 * k)) as usize & 255];
        for (d, s) in out.iter_mut().zip(row) {
            *d ^= s;
        }
    }
    out
}

/// One constraint row of one component: its three operands, 64 instances a word.
pub(super) struct Operands<'a> {
    pub component: usize,
    pub row: usize,
    pub words: [&'a [u64]; 3],
}

impl Operands<'_> {
    fn packs(&self) -> usize {
        self.words.iter().map(|w| w.len()).max().unwrap()
    }
    #[inline]
    fn word(&self, j: usize, pack: usize) -> u64 {
        self.words[j].get(pack).copied().unwrap_or(0)
    }
}

/// The pack weights: fixed on the low `INNER` pack coordinates, `eq` above.
pub(super) fn pack_weights(q_high: &[F128]) -> (Vec<F128>, Vec<F128>) {
    let m = INNER.min(q_high.len());
    let rest = eq_table(&q_high[m..]);
    let low: Vec<F128> = inner()[..1 << m].iter().map(|&w| native(w)).collect();
    let mut all = Vec::with_capacity(rest.len() << m);
    for &r in &rest {
        all.extend(low.iter().map(|&w| w * r));
    }
    (all, rest)
}

/// [`message`] one byte at a time.
#[cfg(test)]
fn message_reference(
    rows: &[Operands],
    rest: &[F128],
    scale: impl Fn(&Operands) -> F128 + Sync,
) -> Vec<F128> {
    let t = tables();
    parallel::map_reduce_with_state(
        rows.len(),
        || (),
        || vec![F128::ZERO; MESSAGE],
        |(), out, i| {
            let row = &rows[i];
            let scale = scale(row);
            if scale == F128::ZERO {
                return;
            }
            let packs = row.packs();
            for (block, &weight) in rest.iter().enumerate().take(packs.div_ceil(128)) {
                let mut sum = [F128::ZERO; MESSAGE];
                for j in 0..16 {
                    let first = 128 * block + 8 * j;
                    if first >= packs {
                        break;
                    }
                    // Eight packs weighted by powers of u: shifts, then one reduction.
                    let mut shifted = [0u16; MESSAGE];
                    for i in 0..8.min(packs - first) {
                        let [a, b, c] = std::array::from_fn(|o| extend(t, row.word(o, first + i)));
                        for x in 0..MESSAGE {
                            let v = t.mul[(a[x] as usize) << 8 | b[x] as usize] ^ c[x];
                            shifted[x] ^= (v as u16) << i;
                        }
                    }
                    for x in 0..MESSAGE {
                        let v = shifted[x] as u8 ^ t.reduce[(shifted[x] >> 8) as usize];
                        sum[x] += t.convert[j << 8 | v as usize];
                    }
                }
                let weight = weight * scale;
                for (o, v) in out.iter_mut().zip(sum) {
                    *o += weight * v;
                }
            }
        },
        |mut a, b| {
            for (v, w) in a.iter_mut().zip(b) {
                *v += w;
            }
            a
        },
    )
}

/// The sliced values on L of the polynomial with the bits of `word` on S.
#[inline(always)]
fn sliced(t: &Tables, word: u64) -> [u64; 8] {
    let mut out = [0u64; 8];
    for k in 0..8 {
        let row = &t.planes[k << 8 | (word >> (8 * k)) as usize & 255];
        for (d, s) in out.iter_mut().zip(row) {
            *d ^= s;
        }
    }
    out
}

/// The field element whose coordinates in the basis of the pack weights are
/// the 128 bits of `halves`.
#[inline(always)]
fn convert(t: &Tables, halves: [u64; 2]) -> F128 {
    let mut out = F128::ZERO;
    for (h, word) in halves.into_iter().enumerate() {
        for k in 0..8 {
            out += t.convert[(8 * h + k) << 8 | (word >> (8 * k)) as usize & 255];
        }
    }
    out
}

/// The weighted product polynomial on L: for each of its 64 points, the sum
/// over rows and packs of `weight * (a b + c)`.
pub(super) fn message(
    rows: &[Operands],
    rest: &[F128],
    scale: impl Fn(&Operands) -> F128 + Sync,
) -> Vec<F128> {
    #[cfg(all(feature = "rs64-gfni", target_arch = "x86_64"))]
    if gfni::available() {
        let _span = tracing::info_span!("RS64 GFNI").entered();
        // SAFETY: both features are checked once per proof, before dispatch.
        return unsafe { gfni::message(rows, rest, scale) };
    }
    portable_message(rows, rest, scale)
}

/// The 64 points are sliced across one word, so a product of two extended
/// packs is 64 word ANDs. Eight packs weighted by powers of `u` add as shifted
/// polynomials and reduce once. The `c` term is linear, so its weighted bits
/// are summed on S and extended once at the end.
fn portable_message(
    rows: &[Operands],
    rest: &[F128],
    scale: impl Fn(&Operands) -> F128 + Sync,
) -> Vec<F128> {
    use donor::__generic::transpose64;
    let t = tables();
    let sums = parallel::map_reduce_with_state(
        rows.len(),
        || (),
        || vec![F128::ZERO; 2 * MESSAGE],
        |(), out, i| {
            let row = &rows[i];
            let scale = scale(row);
            if scale == F128::ZERO {
                return;
            }
            let packs = row.packs();
            for (block, &weight) in rest.iter().enumerate().take(packs.div_ceil(128)) {
                let first = 128 * block;
                let live = 128.min(packs - first);
                let mut products = [[0u64; 64]; 2];
                let mut linear = [[0u64; 64]; 2];
                for j in 0..live.div_ceil(8) {
                    let mut shifted = [0u64; 22];
                    for i in 0..8.min(live - 8 * j) {
                        let pack = first + 8 * j + i;
                        let a = sliced(t, row.word(0, pack));
                        let b = sliced(t, row.word(1, pack));
                        let mut product = [0u64; 15];
                        for x in 0..8 {
                            for y in 0..8 {
                                product[x + y] ^= a[x] & b[y];
                            }
                        }
                        for (d, s) in shifted[i..i + 15].iter_mut().zip(product) {
                            *d ^= s;
                        }
                        linear[j / 8][8 * (j % 8) + i] = row.word(2, pack);
                    }
                    // u^8 = u^4 + u^3 + u + 1, from the top plane down.
                    for p in (8..22).rev() {
                        let h = shifted[p];
                        shifted[p - 8] ^= h;
                        shifted[p - 7] ^= h;
                        shifted[p - 5] ^= h;
                        shifted[p - 4] ^= h;
                    }
                    products[j / 8][8 * (j % 8)..][..8].copy_from_slice(&shifted[..8]);
                }
                for half in products.iter_mut().chain(&mut linear) {
                    transpose64(half);
                }
                let weight = weight * scale;
                for x in 0..MESSAGE {
                    out[x] += weight * convert(t, [products[0][x], products[1][x]]);
                    out[MESSAGE + x] += weight * convert(t, [linear[0][x], linear[1][x]]);
                }
            }
        },
        |mut a, b| {
            for (v, w) in a.iter_mut().zip(b) {
                *v += w;
            }
            a
        },
    );
    let (products, linear) = sums.split_at(MESSAGE);
    (0..MESSAGE)
        .map(|x| {
            linear
                .iter()
                .enumerate()
                .fold(products[x], |v, (i, &c)| v + c * t.unit[MESSAGE * i + x])
        })
        .collect()
}

/// Each pack's three operands at the instance weights `mu`.
pub(super) fn fold(rows: &[Operands], mu: &[F128]) -> Vec<Vec<[F128; 3]>> {
    assert_eq!(mu.len(), 1 << LOW);
    let mut table = vec![F128::ZERO; 8 << 8];
    for k in 0..8 {
        for v in 1..256usize {
            let bit = v.trailing_zeros() as usize;
            table[k << 8 | v] = table[k << 8 | (v & (v - 1))] + mu[8 * k + bit];
        }
    }
    let at = |word: u64| {
        (0..8).fold(F128::ZERO, |v, k| {
            v + table[k << 8 | (word >> (8 * k)) as usize & 255]
        })
    };
    parallel::map_collect(rows.len(), |i| {
        let row = &rows[i];
        (0..row.packs())
            .map(|p| std::array::from_fn(|j| at(row.word(j, p))))
            .collect()
    })
}

/// For each instance of a pack, the weighted sum of its operand bits over
/// rows and packs: `scale(row) * packs[pack]` times the bit.
///
/// A word adds its weight to one bucket per byte, and the buckets are split
/// into the 64 sums at the end, so no bit is visited.
pub(super) fn normalize(rows: &[(F128, &[u64])], packs: &[F128]) -> Vec<F128> {
    let buckets = parallel::map_reduce_with_state(
        rows.len(),
        || (),
        || vec![F128::ZERO; 8 << 8],
        |(), buckets, i| {
            let (scale, words) = rows[i];
            if scale == F128::ZERO {
                return;
            }
            for (&word, &pack) in words.iter().zip(packs) {
                if word == 0 {
                    continue;
                }
                let weight = scale * pack;
                for k in 0..8 {
                    buckets[k << 8 | (word >> (8 * k)) as usize & 255] += weight;
                }
            }
        },
        |mut a, b| {
            for (v, w) in a.iter_mut().zip(b) {
                *v += w;
            }
            a
        },
    );
    (0..1 << LOW)
        .map(|l| {
            let (k, bit) = (l / 8, l % 8);
            (0..256)
                .filter(|v| v >> bit & 1 == 1)
                .fold(F128::ZERO, |sum, v| sum + buckets[k << 8 | v])
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verifier::rs64;

    fn next(x: &mut u64) -> u64 {
        *x = x
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        *x
    }

    #[test]
    fn message_kernels_agree_on_partial_blocks_and_missing_columns() {
        let mut seed = 23;
        let [a, b, c] =
            std::array::from_fn(|_| (0..257).map(|_| next(&mut seed)).collect::<Vec<_>>());
        let rest = [F128::new(3, 2), F128::ZERO, F128::new(7, 29)];
        let scale = |row: &Operands<'_>| F128::new(row.component as u64, row.row as u64);
        for n in [0, 1, 7, 8, 9, 63, 64, 65, 127, 128, 129, 257] {
            let rows = [
                Operands {
                    component: 1,
                    row: 9,
                    words: [&a[..n], &b[..n], &c[..n]],
                },
                Operands {
                    component: 3,
                    row: 1,
                    words: [&b[..n], &a[..n / 2], &[]],
                },
                Operands {
                    component: 2,
                    row: 0,
                    words: [&[], &[], &b[..n]],
                },
                Operands {
                    component: 0,
                    row: 0,
                    words: [&c, &b, &a],
                },
            ];
            let expected = message_reference(&rows, &rest, scale);
            assert_eq!(portable_message(&rows, &rest, scale), expected, "{n} packs");
            assert_eq!(message(&rows, &rest, scale), expected, "{n} packs");
        }
    }

    /// The message is the product polynomial of the folded operands, wherever it is evaluated.
    #[test]
    fn message_interpolates_the_weighted_products() {
        let mut seed = 7;
        let packs = 300;
        let a: Vec<u64> = (0..packs).map(|_| next(&mut seed)).collect();
        let b: Vec<u64> = (0..packs).map(|_| next(&mut seed)).collect();
        let c: Vec<u64> = a.iter().zip(&b).map(|(a, b)| a & b).collect();
        let rows = [Operands {
            component: 0,
            row: 0,
            words: [&a, &b, &c],
        }];
        let q: Vec<F128> = (0..9)
            .map(|_| F128::new(next(&mut seed), next(&mut seed)))
            .collect();
        let (weights, rest) = pack_weights(&q);
        let sent = message(&rows, &rest, |_| F128::ONE);
        assert_eq!(sent, message_reference(&rows, &rest, |_| F128::ONE));
        let z = crate::E::new(next(&mut seed), next(&mut seed));
        let mu: Vec<F128> = rs64::weights(z).into_iter().map(native).collect();
        let folded = &fold(&rows, &mu)[0];
        let expected = folded
            .iter()
            .zip(&weights)
            .fold(F128::ZERO, |v, ([a, b, c], &w)| v + w * (*a * *b + *c));
        assert_eq!(native(rs64::evaluate(&scalars(&sent), z)), expected);
        // A broken instance makes the polynomial nonzero on S, so the two disagree.
        let mut wrong = c.clone();
        wrong[123] ^= 1 << 40;
        let rows = [Operands {
            component: 0,
            row: 0,
            words: [&a, &b, &wrong],
        }];
        let sent = message(&rows, &rest, |_| F128::ONE);
        let folded = &fold(&rows, &mu)[0];
        let expected = folded
            .iter()
            .zip(&weights)
            .fold(F128::ZERO, |v, ([a, b, c], &w)| v + w * (*a * *b + *c));
        assert_ne!(native(rs64::evaluate(&scalars(&sent), z)), expected);
    }
}
