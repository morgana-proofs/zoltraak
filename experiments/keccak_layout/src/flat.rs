use crate::{BITS, F128, POSITION_VARS, State, kernels, native, protocol};
use donor::__generic::{PolyEval, PowerBasis};
use primitives::field::{F128x8, Prod8};
use primitives::multilinear::{eq_table, poly_eval};
use primitives::transcript::ProverState;
use verifier::{Digest, Proof};

pub struct Scratch {
    tables: [[Vec<F128>; 3]; 2],
    eq: Vec<F128>,
    linear: [[Vec<F128>; 2]; 2],
    skip: kernels::WeightedPolys,
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "avx2",
        target_feature = "gfni"
    ))]
    mixed: Option<kernels::NativeMixed>,
}
impl Scratch {
    pub fn new(n: usize) -> Self {
        Self {
            tables: std::array::from_fn(|_| std::array::from_fn(|_| vec![F128::ZERO; 8 * n])),
            eq: vec![F128::ZERO; (8 * n).next_power_of_two()],
            linear: std::array::from_fn(|_| std::array::from_fn(|_| vec![F128::ZERO; 1600])),
            skip: kernels::WeightedPolys::default(),
            #[cfg(all(
                target_arch = "x86_64",
                target_feature = "avx2",
                target_feature = "gfni"
            ))]
            mixed: (7 * n >= 64).then(kernels::NativeMixed::new),
        }
    }
    pub fn bytes(&self) -> usize {
        #[cfg(all(
            target_arch = "x86_64",
            target_feature = "avx2",
            target_feature = "gfni"
        ))]
        let mixed_bytes = self.mixed.as_ref().map_or(0, kernels::NativeMixed::bytes);
        #[cfg(not(all(
            target_arch = "x86_64",
            target_feature = "avx2",
            target_feature = "gfni"
        )))]
        let mixed_bytes = 0;
        (self
            .tables
            .iter()
            .flat_map(|x| x.iter())
            .map(Vec::len)
            .sum::<usize>()
            + self.eq.len()
            + 4 * 1600)
            * size_of::<F128>()
            + self.skip.bytes()
            + mixed_bytes
    }
}

pub fn prove(
    cache: &native::Cache,
    inputs: &[State],
    outputs: &[State],
    statement: Digest,
    scratch: &mut Scratch,
) -> Proof {
    let mut ps = protocol::transcript(protocol::FLAT_LABEL, statement);
    let output = protocol::bind_output(&mut ps, outputs);
    let _span = tracing::info_span!("Flat reduction").entered();
    let mut claim = protocol::first_flat(&mut ps, cache.n, &output);
    for round in (0..24).rev() {
        claim = prove_round(&mut ps, cache, inputs, round, claim, scratch);
    }
    ps.into_proof()
}

fn product(
    cache: &native::Cache,
    round: usize,
    point: &[F128],
    scratch: &mut [F128],
) -> [F128; 47] {
    let _span = tracing::info_span!("Flat product").entered();
    let low = eq_table(&point[..7]);
    let fold = kernels::InstanceCoefficientFold::new(&low);
    let high = kernels::eq_prefix(&point[7..], cache.n, scratch);
    let mut acc = std::array::from_fn::<_, 6, _>(|_| Prod8::ZERO);
    let mut expanded = [0u32; 128];
    let mut coefficients = [F128::ZERO; 64];
    for (i, state) in cache.round(round).iter().enumerate() {
        native::expand(state, &mut expanded);
        fold.fold(&expanded, &mut coefficients);
        let w = F128x8::splat(high[i]);
        for (a, c) in acc.iter_mut().zip(coefficients.as_chunks::<8>().0) {
            *a ^= w.mul_unreduced(F128x8::from_array(c));
        }
    }
    let coefficients = acc.map(|a| a.reduce_lanes().to_array());
    std::array::from_fn(|i| coefficients[i / 8][i % 8])
}

fn skip(
    cache: &native::Cache,
    round: usize,
    point: &[F128],
    basis: &PowerBasis,
    eval: &PolyEval,
    scratch: &mut Scratch,
) -> [F128; 81] {
    let _span = tracing::info_span!("Flat skip").entered();
    let high = kernels::eq_prefix(&point[4..], 8 * cache.n - 1, &mut scratch.eq);
    scratch.skip.clear();
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "avx2",
        target_feature = "gfni"
    ))]
    if let Some(mixed) = &mut scratch.mixed {
        mixed.clear();
    }
    let mut expanded = [0u32; 128];
    for (i, state) in cache.round(round).iter().enumerate() {
        native::expand(state, &mut expanded);
        for block in 0..4 {
            let products = kernels::products_view(&expanded, block);
            let mut view_scratch = [0u32; 16];
            for half in 0..2 {
                if 2 * block + half == 7 {
                    continue;
                }
                let w = basis.to_poly(high[8 * i + 2 * block + half]);
                scratch.skip.add_raw(0, &products[16 * half..][..16], w);
                #[cfg(all(
                    target_arch = "x86_64",
                    target_feature = "avx2",
                    target_feature = "gfni"
                ))]
                if let Some(mixed) = &mut scratch.mixed {
                    mixed.add(state, 2 * block + half, w);
                    continue;
                }
                let a = kernels::extend_group(native::group_view(
                    &expanded,
                    2 * block + half,
                    1,
                    &mut view_scratch,
                ));
                let b = kernels::extend_group(native::group_view(
                    &expanded,
                    2 * block + half,
                    2,
                    &mut view_scratch,
                ));
                scratch.skip.add_mixed(&a, &b, w);
            }
        }
    }
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "avx2",
        target_feature = "gfni"
    ))]
    let polynomials = {
        let mut polys = scratch.skip.polynomials();
        if let Some(mixed) = &mut scratch.mixed {
            for (poly, add) in polys[16..].iter_mut().zip(mixed.finish()) {
                for (limb, add) in poly.iter_mut().zip(add) {
                    *limb ^= add;
                }
            }
        }
        polys
    };
    #[cfg(not(all(
        target_arch = "x86_64",
        target_feature = "avx2",
        target_feature = "gfni"
    )))]
    let polynomials = scratch.skip.polynomials();
    let values = polynomials.map(|p| eval.eval(&p));
    let mut out = [F128::ZERO; 81];
    for i in 0..16 {
        out[kernels::ternary(i)] = values[i];
    }
    for (i, j) in kernels::mixed_points().into_iter().enumerate() {
        out[j] = values[16 + i];
    }
    out
}

fn build_tables(
    cache: &native::Cache,
    round: usize,
    point: &[F128],
    s: F128,
    scratch: &mut Scratch,
) {
    let _span = tracing::info_span!("Flat tables").entered();
    let map = kernels::NativeGroupFold::new(s, point);
    let mut rows = [[0u64; 4]; 64];
    let mut values = [F128::ZERO; 64];
    let (mut buffered, mut produced) = (0, 0);
    for (i, state) in cache.round(round).iter().enumerate() {
        for group in 0..7 {
            for side in 0..3 {
                rows[buffered] = std::array::from_fn(|k| {
                    let lane = 4 * group + k;
                    if lane < 25 {
                        state[native::along_lane(lane, side)]
                    } else {
                        0
                    }
                });
                buffered += 1;
                produced += 1;
                if buffered == 64 {
                    map.tile(&rows, &mut values);
                    scatter_tables(scratch, &values, produced - 64);
                    buffered = 0;
                }
            }
        }
        for table in &mut scratch.tables[0] {
            table[8 * i + 7] = F128::ZERO;
        }
    }
    if buffered != 0 {
        map.tile(&rows, &mut values);
        scatter_tables(scratch, &values[..buffered], produced - buffered);
    }
}

fn scatter_tables(scratch: &mut Scratch, values: &[F128], start: usize) {
    for (j, &value) in values.iter().enumerate() {
        let index = start + j;
        let instance = index / 21;
        let group = index % 21 / 3;
        let side = index % 3;
        scratch.tables[0][side][8 * instance + group] = value;
    }
}

fn prove_round(
    ps: &mut ProverState,
    cache: &native::Cache,
    inputs: &[State],
    round: usize,
    claim: protocol::Claim,
    scratch: &mut Scratch,
) -> protocol::Claim {
    let polynomial = product(cache, round, &claim.point, &mut scratch.eq);
    ps.add_scalars(&polynomial);
    let s = ps.grind_sample(verifier::grinding_bits(46), |s| s.c1 != 0);
    let basis_span = tracing::info_span!("Flat power basis").entered();
    let basis = PowerBasis::new(s).expect("s outside F64");
    let eval = PolyEval::new(s, 24);
    drop(basis_span);
    let kappa = donor::__generic::mu_at(s).iter().copied().sum::<F128>();
    let mut value = poly_eval(&polynomial, s);
    let mut sums = skip(cache, round, &claim.point, &basis, &eval, scratch).to_vec();
    let mut point = Vec::with_capacity(claim.point.len());
    for i in 0..4 {
        let later = eq_table(&claim.point[i + 1..4]);
        let h: [F128; 3] = std::array::from_fn(|d| {
            later
                .iter()
                .enumerate()
                .map(|(b, &w)| w * sums[d + 3 * kernels::ternary(b)])
                .sum()
        });
        let coeffs = [h[0], h[0] + h[1] + h[2], h[2]];
        ps.add_round_poly(&coeffs, true);
        let r = ps.sample();
        value = poly_eval(&coeffs, r);
        point.push(r);
        sums = sums
            .as_chunks::<3>()
            .0
            .iter()
            .map(|v| v[0] + r * (v[0] + v[1]) + (r.square() + r) * v[2])
            .collect();
    }
    build_tables(cache, round, &point, s, scratch);
    let tail_span = tracing::info_span!("Flat tail").entered();
    let mut live = 8 * cache.n - 1;
    let mut current = 0;
    for &old in &claim.point[4..] {
        let pairs = live.div_ceil(2);
        if !live.is_multiple_of(2) {
            for table in &mut scratch.tables[current] {
                table[live] = F128::ZERO;
            }
        }
        let weights = kernels::eq_prefix(&claim.point[point.len() + 1..], pairs, &mut scratch.eq);
        let views = scratch.tables[current].each_ref().map(|v| &v[..2 * pairs]);
        let (zero, infinity) = kernels::tail_round(views, weights, kappa);
        let linear = if old != F128::ZERO {
            (value + zero) * old.inv() + infinity
        } else {
            tail_linear(views, weights, kappa)
        };
        let coeffs = [zero, linear, infinity];
        ps.add_round_poly(&coeffs, true);
        let r = ps.sample();
        point.push(r);
        value = poly_eval(&coeffs, r);
        let (a, b) = scratch.tables.split_at_mut(1);
        let (src, dst) = if current == 0 {
            (&a[0], &mut b[0])
        } else {
            (&b[0], &mut a[0])
        };
        for side in 0..3 {
            pcs::whir::__fold_adjacent(&mut dst[side][..pairs], &src[side][..2 * pairs], r);
        }
        live = pairs;
        current = 1 - current;
    }
    let terminal = std::array::from_fn::<_, 3, _>(|side| scratch.tables[current][side][0]);
    ps.add_scalars(&terminal);
    drop(tail_span);
    ps.grind(verifier::grinding_bits(2));
    let beta = ps.sample();
    let next_value = terminal[0] + beta * (terminal[1] + beta * terminal[2]);
    linear_bridge(
        ps,
        cache,
        inputs,
        round,
        protocol::Claim {
            point,
            mu: donor::__generic::mu_at(s),
            value: next_value,
        },
        beta,
        scratch,
    )
}

fn tail_linear(tables: [&[F128]; 3], weights: &[F128], kappa: F128) -> F128 {
    let [x, y, z] = tables;
    weights
        .iter()
        .enumerate()
        .map(|(j, &w)| {
            w * (kappa * (x[2 * j] + x[2 * j + 1] + z[2 * j] + z[2 * j + 1])
                + y[2 * j] * (z[2 * j] + z[2 * j + 1])
                + (y[2 * j] + y[2 * j + 1]) * z[2 * j])
        })
        .sum()
}

fn linear_bridge(
    ps: &mut ProverState,
    cache: &native::Cache,
    inputs: &[State],
    round: usize,
    claim: protocol::Claim,
    beta: F128,
    scratch: &mut Scratch,
) -> protocol::Claim {
    let _span = tracing::info_span!("Flat linear bridge").entered();
    let protocol::Claim {
        point,
        mu,
        mut value,
    } = claim;
    let head = eq_table(&point[..7]);
    let mut before = [F128::ZERO; BITS];
    for lane in 0..25 {
        for q in 0..4 {
            let h = head[4 * lane + q]
                + beta
                    * (head[4 * native::along_lane(lane, 4) + q]
                        + beta * head[4 * native::along_lane(lane, 3) + q]);
            for a in 0..16 {
                before[64 * lane + 16 * q + a] = mu[a] * h;
            }
        }
    }
    linear_transpose_into(&before, &mut scratch.linear[1][0]);
    let instance = &point[7..];
    let field_span = tracing::info_span!("Flat instance fold").entered();
    fold_instances(
        cache.n,
        instance,
        |i, lane| {
            if round == 0 {
                inputs[i][lane]
            } else {
                native::output_word(&cache.round(round - 1)[i], round - 1, lane)
            }
        },
        &mut scratch.linear[0][0],
        &mut scratch.eq,
    );
    drop(field_span);
    let sum_span = tracing::info_span!("Flat linear sumcheck").entered();
    let (mut current, mut live) = (0, BITS);
    let mut position = Vec::with_capacity(POSITION_VARS);
    for _ in 0..POSITION_VARS {
        let pairs = live.div_ceil(2);
        if live % 2 != 0 {
            for side in 0..2 {
                scratch.linear[side][current][live] = F128::ZERO;
            }
        }
        let (zero, infinity) = pcs::whir::__adjacent_dots(
            &scratch.linear[0][current][..2 * pairs],
            &scratch.linear[1][current][..2 * pairs],
        );
        let coefficients = [zero, value + infinity, infinity];
        ps.add_round_poly(&coefficients, false);
        let r = ps.sample();
        position.push(r);
        value = poly_eval(&coefficients, r);
        for side in 0..2 {
            let (a, b) = scratch.linear[side].split_at_mut(1);
            let (src, dst) = if current == 0 {
                (&a[0], &mut b[0])
            } else {
                (&b[0], &mut a[0])
            };
            pcs::whir::__fold_adjacent(&mut dst[..pairs], &src[..2 * pairs], r);
        }
        current = 1 - current;
        live = pairs;
    }
    let state = scratch.linear[0][current][0];
    ps.add_scalar(state);
    drop(sum_span);
    let mu = eq_table(&position[..4]).try_into().unwrap();
    let mut next = position[4..].to_vec();
    next.extend(instance);
    protocol::Claim {
        value: state,
        mu,
        point: next,
    }
}

/// Donor verifier::keccak::linear_transpose, writing the caller's reusable buffer.
fn linear_transpose_into(w: &[F128; BITS], out: &mut [F128]) {
    let mut g = [F128::ZERO; BITS];
    for lane in 0..25 {
        for z in 0..64 {
            g[64 * lane + z] =
                w[64 * keccak256::PI[lane] + (z + keccak256::RHO[lane] as usize) % 64];
        }
    }
    let mut columns = [F128::ZERO; 320];
    for (j, &weight) in g.iter().enumerate() {
        columns[64 * (j / 64 % 5) + j % 64] += weight;
    }
    for j in 0..BITS {
        let (x, z) = (j / 64 % 5, j % 64);
        out[j] =
            g[j] + columns[64 * ((x + 1) % 5) + z] + columns[64 * ((x + 4) % 5) + (z + 1) % 64];
    }
}

fn fold_instances(
    n: usize,
    point: &[F128],
    word: impl Fn(usize, usize) -> u64,
    out: &mut [F128],
    eq: &mut [F128],
) {
    if n == 1 {
        let w = protocol::prefix_weight(point, 1);
        for lane in 0..25 {
            let bits = word(0, lane);
            for z in 0..64 {
                out[64 * lane + z] = if bits >> z & 1 != 0 { w } else { F128::ZERO };
            }
        }
    } else if n <= 64 {
        fold_tiles::<8>(n, point, word, out, eq)
    } else if n <= 128 {
        fold_tiles::<16>(n, point, word, out, eq)
    } else {
        fold_tiles::<32>(n, point, word, out, eq)
    }
}

fn fold_tiles<const BYTES: usize>(
    n: usize,
    point: &[F128],
    word: impl Fn(usize, usize) -> u64,
    out: &mut [F128],
    eq: &mut [F128],
) {
    use primitives::bit_fold::BitFold;
    let tile = 8 * BYTES;
    let low_vars = tile.ilog2() as usize;
    let fold = BitFold::new(&eq_table(&point[..low_vars]));
    let high = kernels::eq_prefix(&point[low_vars..], n.div_ceil(tile), eq);
    out.fill(F128::ZERO);
    let mut cols = [[0u8; 64]; BYTES];
    let mut sums = [F128::ZERO; 64];
    for (block, &scale) in high.iter().enumerate() {
        for lane in 0..25 {
            for (byte, col) in cols.iter_mut().enumerate() {
                let input = std::array::from_fn(|i| {
                    let row = block * tile + 8 * byte + i;
                    if row < n { word(row, lane) } else { 0 }
                });
                kernels::transpose_words(&input, col);
            }
            fold.fold_columns(&cols, &mut sums);
            for (out, sum) in out[64 * lane..][..64]
                .as_chunks_mut::<8>()
                .0
                .iter_mut()
                .zip(sums.as_chunks::<8>().0)
            {
                let add = F128x8::splat(scale) * F128x8::from_array(sum);
                *out = (F128x8::from_array(out) + add).to_array();
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn nonlinear_messages_and_group_tables_match_dense_field_equations() {
        use primitives::field::gf2_64::mul_wide;
        for n in [1, 3, 17] {
            let (inputs, _) = crate::fixtures(n, 71);
            let cache = native::Cache::generate(&inputs);
            let point = (0..7 + crate::instance_vars(n))
                .map(|j| F128::new(31 * j as u64 + 7, 17 * j as u64 + 3))
                .collect::<Vec<_>>();
            let s = F128::new(0x123456789ab, 0x987654321);
            let basis = PowerBasis::new(s).unwrap();
            let eval = PolyEval::new(s, 24);
            let mut scratch = Scratch::new(n);
            for round in [0, 11, 23] {
                let polynomial = product(&cache, round, &point, &mut scratch.eq);
                let full = eq_table(&point);
                let mut expected = [F128::ZERO; 47];
                let mut expanded = [0u32; 128];
                for (i, state) in cache.round(round).iter().enumerate() {
                    native::expand(state, &mut expanded);
                    for q in 0..100 {
                        let lane = q / 4;
                        let chunk = q % 4;
                        let (a, b, c) = (
                            expanded[q],
                            expanded[4 * native::along_lane(lane, 1) + chunk],
                            expanded[4 * native::along_lane(lane, 2) + chunk],
                        );
                        let p = (mul_wide(donor::rmfe::RMFE.ones as u64, (a ^ c) as u64)
                            ^ mul_wide(b as u64, c as u64)) as u64;
                        for (k, e) in expected.iter_mut().enumerate() {
                            if p >> k & 1 != 0 {
                                *e += full[128 * i + q];
                            }
                        }
                    }
                }
                assert_eq!(polynomial, expected, "product count{n} round{round}");
                let skipped = skip(&cache, round, &point, &basis, &eval, &mut scratch);
                let remaining = eq_table(&point[4..]);
                let kappa = donor::__generic::mu_at(s).into_iter().sum::<F128>();
                let mut expected = [F128::ZERO; 81];
                for (i, state) in cache.round(round).iter().enumerate() {
                    native::expand(state, &mut expanded);
                    for group in 0..7 {
                        let mut temp = [0u32; 16];
                        let values = std::array::from_fn::<_, 3, _>(|side| {
                            let v = native::group_view(&expanded, group, side, &mut temp);
                            std::array::from_fn::<_, 16, _>(|q| eval.eval(&[v[q] as u64, 0, 0]))
                        });
                        for (p, e) in expected.iter_mut().enumerate() {
                            let digits =
                                std::array::from_fn::<_, 4, _>(|b| p / 3usize.pow(b as u32) % 3);
                            let v = values.map(|a| {
                                (0..16)
                                    .filter(|q| {
                                        (0..4).all(|b| digits[b] == 2 || digits[b] == q >> b & 1)
                                    })
                                    .map(|q| a[q])
                                    .sum::<F128>()
                            });
                            let q = v[1] * v[2]
                                + if digits.contains(&2) {
                                    F128::ZERO
                                } else {
                                    kappa * (v[0] + v[2])
                                };
                            *e += remaining[8 * i + group] * q;
                        }
                    }
                }
                assert_eq!(skipped, expected, "skip count{n} round{round}");
                let challenges = &point[..4];
                build_tables(&cache, round, challenges, s, &mut scratch);
                let low = eq_table(challenges);
                for (i, state) in cache.round(round).iter().enumerate() {
                    native::expand(state, &mut expanded);
                    for group in 0..8 {
                        for side in 0..3 {
                            let mut temp = [0u32; 16];
                            let v = native::group_view(&expanded, group, side, &mut temp);
                            let want = (0..16)
                                .map(|q| low[q] * eval.eval(&[v[q] as u64, 0, 0]))
                                .sum::<F128>();
                            assert_eq!(scratch.tables[0][side][8 * i + group], want);
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn field_tail_messages_and_zero_equality_fallback_match_scalar_polynomials() {
        let kappa = F128::new(0x12345678, 0xabcdef);
        for pairs in [1, 3, 7, 8, 9, 16, 17, 65] {
            let tables = std::array::from_fn::<_, 3, _>(|side| {
                (0..2 * pairs)
                    .map(|j| {
                        F128::new(
                            (37 * j + 11 * side + 3) as u64,
                            (57 * j + 13 * side + 7) as u64,
                        )
                    })
                    .collect::<Vec<_>>()
            });
            let weights = (0..pairs)
                .map(|j| F128::new(31 * j as u64 + 7, 19 * j as u64 + 1))
                .collect::<Vec<_>>();
            let (zero, infinity) =
                kernels::tail_round(tables.each_ref().map(|v| v.as_slice()), &weights, kappa);
            let mut coefficients = [F128::ZERO; 3];
            for (j, &w) in weights.iter().enumerate() {
                let (x0, x1, y0, y1, z0, z1) = (
                    tables[0][2 * j],
                    tables[0][2 * j + 1],
                    tables[1][2 * j],
                    tables[1][2 * j + 1],
                    tables[2][2 * j],
                    tables[2][2 * j + 1],
                );
                coefficients[0] += w * (kappa * (x0 + z0) + y0 * z0);
                coefficients[1] +=
                    w * (kappa * (x0 + x1 + z0 + z1) + y0 * (z0 + z1) + (y0 + y1) * z0);
                coefficients[2] += w * (y0 + y1) * (z0 + z1);
            }
            assert_eq!((zero, infinity), (coefficients[0], coefficients[2]));
            assert_eq!(
                tail_linear(tables.each_ref().map(|v| v.as_slice()), &weights, kappa),
                coefficients[1]
            );
        }
    }

    #[test]
    fn tiled_native_fold_and_linear_transpose_match_independent_definitions() {
        for n in [1, 3, 17, 65, 129, 257] {
            let (inputs, _) = crate::fixtures(n, n as u64);
            let point = (0..crate::instance_vars(n))
                .map(|i| F128::new(i as u64 * 31 + 9, i as u64 + 3))
                .collect::<Vec<_>>();
            let eq_full = eq_table(&point);
            let mut out = vec![F128::ZERO; 1600];
            let mut scratch = vec![F128::ZERO; n.next_power_of_two()];
            fold_instances(n, &point, |i, lane| inputs[i][lane], &mut out, &mut scratch);
            for (j, &out) in out.iter().enumerate() {
                let want = inputs
                    .iter()
                    .zip(&eq_full)
                    .filter(|(state, _)| state[j / 64] >> (j % 64) & 1 != 0)
                    .map(|(_, &w)| w)
                    .sum::<F128>();
                assert_eq!(out, want, "count{n},bit{j}");
            }
        }
        let before = std::array::from_fn(|j| F128::new(j as u64 * 19 + 1, j as u64 * 73 + 9));
        let mut got = vec![F128::ZERO; 1600];
        linear_transpose_into(&before, &mut got);
        assert_eq!(got, verifier::keccak::linear_transpose(&before));
    }
}
