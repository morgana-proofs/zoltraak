//! Schedule the existing small RMFE skip kernels across components and residue partitions.

use super::*;

#[cfg(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "gfni"
))]
mod native {
    use super::super::super::skip_gfni::{SkipBlock, SkipKernel};
    use super::*;

    enum Block<'a> {
        Two(Box<SkipBlock<'a, 2, 8>>),
        Four(Box<SkipBlock<'a, 4, 8>>),
        Eight(Box<SkipBlock<'a, 8, 24>>),
        Sixteen(Box<SkipBlock<'a, 16, 72>>),
    }
    impl<'a> Block<'a> {
        fn new(
            kernel: &'a SkipKernel,
            group: usize,
            read: impl Fn(usize) -> [u64; 4],
            part: usize,
            parts: usize,
        ) -> Self {
            macro_rules! make {
                ($g:literal,$s:literal,$variant:ident) => {{
                    let mut block = kernel.compact_scratch::<$g, $s>();
                    block.accumulate_compact(read, part, parts);
                    Self::$variant(block)
                }};
            }
            match group {
                2 => make!(2, 8, Two),
                4 => make!(4, 8, Four),
                8 => make!(8, 24, Eight),
                16 => make!(16, 72, Sixteen),
                _ => unreachable!(),
            }
        }
        fn merge(&mut self, other: &Self) {
            match (self, other) {
                (Self::Two(a), Self::Two(b)) => a.merge(b),
                (Self::Four(a), Self::Four(b)) => a.merge(b),
                (Self::Eight(a), Self::Eight(b)) => a.merge(b),
                (Self::Sixteen(a), Self::Sixteen(b)) => a.merge(b),
                _ => unreachable!(),
            }
        }
        fn reconstruct(&mut self) {
            match self {
                Self::Two(a) => a.reconstruct(),
                Self::Four(a) => a.reconstruct(),
                Self::Eight(a) => a.reconstruct(),
                Self::Sixteen(a) => a.reconstruct(),
            }
        }
        fn get(&self, i: usize) -> [u64; 3] {
            match self {
                Self::Two(a) => a.get(i),
                Self::Four(a) => a.get(i),
                Self::Eight(a) => a.get(i),
                Self::Sixteen(a) => a.get(i),
            }
        }
    }

    pub(super) fn mixed(
        inputs: &[Input<'_>],
        field: &PowerField,
        s: F128,
    ) -> Vec<(Vec<F128>, Vec<F128>)> {
        // Each constructor runs inline inside this common dispatch. Its residue maps
        // and all SIMD arithmetic are the same as the wide and single-component paths.
        let kernels = parallel::map_collect(inputs.len(), |c| {
            let input = &inputs[c];
            (input.source.written() > 1).then(|| {
                let weights = input
                    .weights
                    .iter()
                    .map(|&w| field.to_poly(w))
                    .collect::<Vec<_>>();
                SkipKernel::new_with(
                    &weights,
                    &input.source.layout(input.index),
                    !input.source.count.is_multiple_of(256),
                    super::super::super::dispatch::Dispatch::Inline,
                )
            })
        });
        struct Group {
            c: usize,
            size: usize,
            first: usize,
            weight: F128,
            partial: bool,
        }
        let groups = inputs
            .iter()
            .enumerate()
            .flat_map(|(c, input)| {
                let full = input.source.written() / 16;
                input
                    .group_weights
                    .iter()
                    .enumerate()
                    .filter_map(move |(g, &weight)| {
                        let partial = g == full;
                        let size = if partial {
                            (input.source.written() % 16).next_power_of_two()
                        } else {
                            16
                        };
                        (size > 1).then_some(Group {
                            c,
                            size,
                            first: 16 * g,
                            weight,
                            partial,
                        })
                    })
            })
            .collect::<Vec<_>>();
        let workers = parallel::num_threads();
        let fanout = (if workers == 1 { 1 } else { 2 * workers })
            .div_ceil(groups.len().max(1))
            .max(1);
        let parts = groups
            .iter()
            .map(|g| fanout.min(kernels[g.c].as_ref().unwrap().work_items().max(1)))
            .collect::<Vec<_>>();
        let jobs = groups
            .iter()
            .enumerate()
            .flat_map(|(g, _)| (0..parts[g]).map(move |part| (g, part)))
            .collect::<Vec<_>>();
        let mut blocks = parallel::map_collect(jobs.len(), |i| {
            let (g, part) = jobs[i];
            let group = &groups[g];
            let input = &inputs[group.c];
            Block::new(
                kernels[group.c].as_ref().unwrap(),
                group.size,
                |j| {
                    let mut words = [0; 4];
                    for q in 0..group.size {
                        if group.first + q < input.source.written() {
                            words[q / 4] |=
                                u64::from(input.source.pool(input.index, group.first + q)[j])
                                    << (16 * (q % 4));
                        }
                    }
                    words
                },
                part,
                parts[g],
            )
        });
        let mut ranges = Vec::with_capacity(groups.len());
        let mut rest = blocks.as_mut_slice();
        for &n in &parts {
            let (group, next) = rest.split_at_mut(n);
            ranges.push(group);
            rest = next;
        }
        parallel::chunks_mut(&mut ranges, 1, |_, groups| {
            let (first, rest) = groups[0].split_first_mut().unwrap();
            for other in rest {
                first.merge(other);
            }
            first.reconstruct();
        });
        let mut polys = inputs
            .iter()
            .map(|input| {
                (
                    vec![[0; 5]; mixed_patterns(16).len()],
                    vec![
                        [0; 5];
                        mixed_patterns((input.source.written() % 16).max(1).next_power_of_two())
                            .len()
                    ],
                )
            })
            .collect::<Vec<_>>();
        for (g, blocks) in groups.iter().zip(ranges) {
            let sums = if g.partial {
                &mut polys[g.c].1
            } else {
                &mut polys[g.c].0
            };
            let weight = field.to_poly(g.weight);
            for (i, sum) in sums.iter_mut().enumerate() {
                add_mul(sum, &blocks[0].get(i), &weight);
            }
        }
        let eval = tracing::info_span!("Skip polynomial tables").in_scope(|| PolyEval::new(s, 40));
        polys
            .into_iter()
            .map(|(a, b)| {
                (
                    a.iter().map(|p| eval.eval(p)).collect(),
                    b.iter().map(|p| eval.eval(p)).collect(),
                )
            })
            .collect()
    }
}

struct Input<'a> {
    source: &'a CompactCircuit,
    index: usize,
    #[cfg(all(
        target_arch = "x86_64",
        target_feature = "avx2",
        target_feature = "gfni"
    ))]
    weights: &'a [F128],
    group_weights: Vec<F128>,
    #[cfg(not(all(
        target_arch = "x86_64",
        target_feature = "avx2",
        target_feature = "gfni"
    )))]
    fold: &'a WireFold,
}

impl CompactLayer {
    pub(in super::super) fn skips(
        layers: &mut [(usize, &mut Self)],
        field: Arc<PowerField>,
        s: F128,
    ) -> Vec<F128> {
        let _span = tracing::info_span!("R1CS skip").entered();
        let inputs = layers
            .iter()
            .map(|(_, layer)| Input {
                source: &layer.source,
                index: layer.index,
                #[cfg(all(
                    target_arch = "x86_64",
                    target_feature = "avx2",
                    target_feature = "gfni"
                ))]
                weights: &layer.weights,
                group_weights: eq_prefix(&layer.point[SKIP..], layer.source.written().div_ceil(16)),
                #[cfg(not(all(
                    target_arch = "x86_64",
                    target_feature = "avx2",
                    target_feature = "gfni"
                )))]
                fold: layer.fold.as_ref().unwrap(),
            })
            .collect::<Vec<_>>();
        #[cfg(all(
            target_arch = "x86_64",
            target_feature = "avx2",
            target_feature = "gfni"
        ))]
        let mixed = native::mixed(&inputs, &field, s);
        #[cfg(not(all(
            target_arch = "x86_64",
            target_feature = "avx2",
            target_feature = "gfni"
        )))]
        let mixed = parallel::map_collect(inputs.len(), |c| {
            let input = &inputs[c];
            let full = input.source.written() / 16;
            let partial = input.source.written() % 16;
            (
                mixed_portable(input, s, 16, 0, &input.group_weights[..full]),
                if partial > 1 {
                    mixed_portable(
                        input,
                        s,
                        partial.next_power_of_two(),
                        full,
                        &input.group_weights[full..],
                    )
                } else {
                    vec![]
                },
            )
        });
        let weights = inputs
            .into_iter()
            .map(|i| i.group_weights)
            .collect::<Vec<_>>();
        let mut sum = vec![F128::ZERO; TERNARY];
        for (((_, layer), weights), (full, last)) in layers.iter_mut().zip(weights).zip(mixed) {
            let values = layer.skip_sums(s, &weights, full, last);
            layer.field = Some(field.clone());
            layer.s = s;
            for (out, v) in sum.iter_mut().zip(values) {
                *out += v;
            }
        }
        sum
    }
}

#[cfg(not(all(
    target_arch = "x86_64",
    target_feature = "avx2",
    target_feature = "gfni"
)))]
fn mixed_portable(
    input: &Input<'_>,
    s: F128,
    group: usize,
    first: usize,
    group_weights: &[F128],
) -> Vec<F128> {
    let k = group.ilog2() as usize;
    let patterns = mixed_patterns(group);
    let layout = input.source.layout(input.index);
    let fold = input.fold;
    let mut native = vec![0u16; layout.pool_width];
    let mut embedded = vec![0u32; layout.pool_width];
    let mut sums = vec![F128::ZERO; patterns.len()];
    for (g, &weight) in group_weights.iter().enumerate() {
        for (i, &pattern) in patterns.iter().enumerate() {
            native.fill(0);
            for q in 0..group {
                if 16 * (first + g) + q >= input.source.written() {
                    break;
                }
                if (0..k).all(|b| {
                    let d = pattern / 3usize.pow(b as u32) % 3;
                    d == 2 || d == (q >> b & 1)
                }) {
                    for (a, &b) in native
                        .iter_mut()
                        .zip(input.source.pool(input.index, 16 * (first + g) + q))
                    {
                        *a ^= b;
                    }
                }
            }
            for (e, &v) in embedded.iter_mut().zip(&native) {
                *e = RMFE.embed(v);
            }
            sums[i] += weight
                * poly_eval(
                    &fold.fold::<false>(&embedded, &layout, 0..fold.tiles.len()),
                    s,
                );
        }
    }
    sums
}
