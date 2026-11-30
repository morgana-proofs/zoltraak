//! Public, count-dependent GKR shapes from prepared native component dimensions.

use crate::Program;
use crate::description::ceil_log;
pub use crate::shared_keccak::SharedKeccak;
use std::cmp::Reverse;

#[derive(Clone, Debug, Default)]
pub struct GkrLayer {
    pub x: usize,
    pub y: usize,
    pub z: usize,
    /// Logical GKR indices map back to semantic component IDs.
    pub components: Vec<usize>,
}

#[derive(Clone, Debug)]
pub struct OutputGroup {
    pub x: usize,
    pub z: usize,
    pub components: Vec<usize>,
}

#[derive(Clone, Debug, Default)]
pub struct GkrLayout {
    pub layers: Vec<GkrLayer>,
    pub outputs: Vec<Option<OutputGroup>>,
    pub shared_keccak: Option<SharedKeccak>,
}

#[derive(Clone, Debug)]
pub(crate) struct PreparedGkr {
    widths: Vec<Vec<usize>>,
    residuals: Vec<usize>,
    order: Vec<usize>,
    shared: Vec<usize>,
}

fn scatter<F: Copy + Default>(ids: &[usize], values: &[F], components: usize) -> Vec<F> {
    let mut out = vec![F::default(); components];
    for (&c, &value) in ids.iter().zip(values) {
        out[c] = value;
    }
    out
}

impl GkrLayer {
    pub fn scatter<F: Copy + Default>(&self, values: &[F], components: usize) -> Vec<F> {
        scatter(&self.components, values, components)
    }
}

impl OutputGroup {
    pub fn scatter<F: Copy + Default>(&self, values: &[F], components: usize) -> Vec<F> {
        scatter(&self.components, values, components)
    }

    /// The old claim's zero extension and the entering output test share this
    /// fresh message. Account for both uses of the extra instance coordinates.
    pub fn degree(&self, extra: usize) -> u128 {
        (2 * extra + self.x + self.z) as u128
    }
}

impl PreparedGkr {
    pub(crate) fn new(program: &Program) -> Self {
        let widths = program
            .components
            .iter()
            .map(|c| c.layers.iter().map(|l| l.left.len()).collect::<Vec<_>>())
            .collect::<Vec<_>>();
        let residuals = program
            .components
            .iter()
            .map(|c| c.residual.len())
            .collect();
        let mut order = (0..widths.len()).collect::<Vec<_>>();
        order.sort_by_key(|&c| (Reverse(widths[c].len()), c));
        let shared = program
            .components
            .iter()
            .enumerate()
            .filter_map(|(c, component)| {
                (component.layers.len() == 24
                    && crate::programs::keccak::has_standard_prefix(component))
                .then_some(c)
            })
            .collect::<Vec<_>>();
        let shared = if program
            .components
            .iter()
            .enumerate()
            .all(|(c, p)| p.layers.len() == 1 || shared.contains(&c))
        {
            shared
        } else {
            Vec::new()
        };
        Self {
            widths,
            residuals,
            order,
            shared,
        }
    }

    pub(crate) fn layout(&self, counts: &[u32]) -> GkrLayout {
        let live = self
            .order
            .iter()
            .copied()
            .filter(|&c| counts[c] != 0)
            .collect::<Vec<_>>();
        let depth = live.first().map_or(0, |&c| self.widths[c].len());
        let layers = (0..depth)
            .map(|i| {
                let components = live
                    .iter()
                    .copied()
                    .take_while(|&c| self.widths[c].len() > i)
                    .collect::<Vec<_>>();
                GkrLayer {
                    x: ceil_log(components.iter().map(|&c| self.widths[c][i]).max().unwrap()),
                    y: ceil_log(
                        components
                            .iter()
                            .map(|&c| counts[c] as usize)
                            .max()
                            .unwrap(),
                    ),
                    z: ceil_log(components.len()),
                    components,
                }
            })
            .collect::<Vec<_>>();
        let outputs = (0..=depth)
            .map(|height| {
                let components = live
                    .iter()
                    .copied()
                    .filter(|&c| self.widths[c].len() == height)
                    .collect::<Vec<_>>();
                (!components.is_empty()).then(|| OutputGroup {
                    x: ceil_log(components.iter().map(|&c| self.residuals[c]).max().unwrap()),
                    z: ceil_log(components.len()),
                    components,
                })
            })
            .collect();
        let mut shared_keccak = SharedKeccak::new(&self.shared, counts, &layers);
        if let Some(shared) = &mut shared_keccak {
            for (index, layer) in shared.layers.iter_mut().enumerate().take(shared.depth - 1) {
                layer.x = ceil_log(
                    layer
                        .components
                        .iter()
                        .filter(|&&c| c != shared.members[0].component)
                        .map(|&c| self.widths[c][index])
                        .chain([1600])
                        .max()
                        .unwrap(),
                );
            }
        }
        GkrLayout {
            layers,
            outputs,
            shared_keccak,
        }
    }
}

impl GkrLayout {
    /// Pack, wire, and component sumcheck rounds; RMFE projections are separate.
    pub fn sumcheck_rounds(&self) -> usize {
        self.layers
            .iter()
            .map(|s| s.y.saturating_sub(4) + s.x + s.z)
            .sum()
    }

    /// Low-level oracle tooling. A fixed Verifier prepares these dimensions once
    /// and derives its layouts from the validated statement instead.
    pub fn new(program: &Program, counts: &[u32]) -> Self {
        PreparedGkr::new(program).layout(counts)
    }
}
