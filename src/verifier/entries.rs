//! Materialize validated graph support for the prover. The graph remains the key.
use super::{Entry, Program, shape::CHANNELS};
use crate::{
    E,
    recursive_tensor::{Contents, Description, NodeId},
};
use std::collections::BTreeMap;

type Coordinate = [usize; 5];
type Support = Vec<(Coordinate, E)>;

struct Edge {
    child: NodeId,
    offset: Coordinate,
    coefficient: E,
}

fn edges(dag: &Description, node: NodeId) -> Vec<Edge> {
    let Contents::Sum(patches) = &dag
        .definition(node)
        .expect("validated tensor node")
        .contents
    else {
        return Vec::new();
    };
    // Coalesce identical occurrences before traversing children. A canceled
    // occurrence can otherwise hide an arbitrarily large dense child.
    let mut combined = BTreeMap::new();
    for patch in patches {
        let offset: Coordinate = patch
            .offsets
            .as_slice()
            .try_into()
            .expect("program tensor rank");
        let entry = combined
            .entry((patch.tensor.index(), offset))
            .or_insert((patch.tensor, E::ZERO));
        entry.1 += E::new(patch.coefficient[0], patch.coefficient[1]);
    }
    combined
        .into_iter()
        .filter_map(|((_, offset), (child, coefficient))| {
            (coefficient != E::ZERO).then_some(Edge {
                child,
                offset,
                coefficient,
            })
        })
        .collect()
}

pub(super) fn expand(program: &Program) -> Vec<Entry> {
    let (dag, root) = program.matrices.description();
    let mut graph: Vec<Option<Vec<Edge>>> = (0..=root.index()).map(|_| None).collect();
    let mut nodes = vec![None; graph.len()];
    let mut uses = vec![0usize; graph.len()];
    let mut pending = vec![root];
    while let Some(node) = pending.pop() {
        let id = node.index();
        if nodes[id].is_some() {
            continue;
        }
        nodes[id] = Some(node);
        let children = edges(dag, node);
        for edge in &children {
            uses[edge.child.index()] += 1;
            pending.push(edge.child);
        }
        graph[id] = Some(children);
    }

    let mut support: Vec<Option<Support>> = (0..graph.len()).map(|_| None).collect();
    for id in 0..graph.len() {
        let Some(node) = nodes[id] else { continue };
        let definition = dag.definition(node).expect("validated tensor node");
        let mut out = Vec::new();
        match &definition.contents {
            Contents::Scalar([lo, hi]) => {
                let value = E::new(*lo, *hi);
                if value != E::ZERO {
                    out.push(([0; 5], value));
                }
            }
            Contents::Sum(_) => {
                for edge in graph[id].as_ref().expect("reachable tensor edges") {
                    let child = edge.child.index();
                    let widths = dag
                        .axis_bits(edge.child)
                        .expect("validated child dimensions");
                    let start: Coordinate =
                        std::array::from_fn(|axis| edge.offset[axis] << widths[axis]);
                    for &(coordinate, value) in
                        support[child].as_ref().expect("earlier tensor support")
                    {
                        let coordinate = std::array::from_fn(|axis| start[axis] + coordinate[axis]);
                        let value = if edge.coefficient == E::ONE {
                            value
                        } else {
                            value * edge.coefficient
                        };
                        out.push((coordinate, value));
                    }
                    uses[child] -= 1;
                    if uses[child] == 0 {
                        support[child] = None;
                    }
                }
                out.sort_unstable_by_key(|(coordinate, _)| *coordinate);
                let mut written = 0;
                for read in 0..out.len() {
                    if written != 0 && out[written - 1].0 == out[read].0 {
                        let value = out[read].1;
                        out[written - 1].1 += value;
                    } else {
                        out[written] = out[read];
                        written += 1;
                    }
                }
                out.truncate(written);
                out.retain(|(_, value)| *value != E::ZERO);
            }
        }
        support[id] = Some(out);
    }
    let mut entries: Vec<_> = support[root.index()]
        .take()
        .expect("root tensor support")
        .into_iter()
        .map(|(coordinate, value)| {
            let [channel, low_row, high_row, source, component] = coordinate;
            assert!(
                source == 1 || source.is_multiple_of(2),
                "validated source coordinates"
            );
            Entry {
                channel: CHANNELS[channel],
                row: (low_row + (high_row << program.words()))
                    .try_into()
                    .expect("validated matrix row"),
                column: (source != 1)
                    .then(|| (source / 2).try_into().expect("validated matrix column")),
                component: component.try_into().expect("validated matrix component"),
                coefficient: [value.c0, value.c1],
            }
        })
        .collect();
    entries.sort_unstable_by_key(|entry| {
        (
            entry.component,
            entry.channel as usize,
            entry.row,
            entry.column,
        )
    });
    entries
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        recursive_tensor::Patch,
        verifier::{Component, Matrices, Profile, ProgramShape, View},
    };

    #[test]
    fn canceled_dense_children_do_not_expand_and_wide_indices_survive() {
        let shape = ProgramShape {
            profile: Profile {
                x_max: 32,
                ..Default::default()
            },
            entry: 0,
            input_bits: 32,
            output_bits: 32,
            tuple_words: 2,
            components: vec![Component {
                view: View::Word,
                boolean_words: None,
                keccak: false,
                slots: [0, 0],
            }],
        };
        let mut dag = Description::new(5);
        let one = dag.scalar(E::ONE);
        let mut dimensions = vec![0, 0, 0, 1, 0];
        let mut dense = dag
            .tensor(dimensions.clone(), vec![Patch::new(one, vec![0; 5])])
            .unwrap();
        for _ in 0..32 {
            dimensions[3] += 1;
            dense = dag
                .tensor(
                    dimensions.clone(),
                    vec![
                        Patch::new(dense, vec![0; 5]),
                        Patch::new(dense, vec![0, 0, 0, 1, 0]),
                    ],
                )
                .unwrap();
        }
        // This child has 2^32 nonzero source columns. Its two equal occurrences cancel.
        let value = dag.scalar(E::new(7, 13));
        let local = dag
            .tensor(
                vec![0, 1, 31, 33, 0],
                vec![
                    Patch::new(dense, vec![0; 5]),
                    Patch::new(dense, vec![0; 5]),
                    Patch::new(
                        value,
                        vec![0, 1, (1usize << 31) - 1, 2 * u32::MAX as usize, 0],
                    ),
                ],
            )
            .unwrap();
        let root = dag
            .tensor(vec![3, 1, 31, 33, 0], vec![Patch::new(local, vec![0; 5])])
            .unwrap();
        let matrices = Matrices::from_description(&shape, dag, root).unwrap();
        let entries = expand(&Program { shape, matrices });
        assert_eq!(entries.len(), 1);
        assert_eq!(entries[0].channel as usize, 0);
        assert_eq!(entries[0].row, u32::MAX);
        assert_eq!(entries[0].column, Some(u32::MAX));
        assert_eq!(entries[0].coefficient, [7, 13]);
    }

    #[cfg(feature = "prover")]
    #[test]
    #[ignore = "full aggregation key materialization and memory audit"]
    fn aggregate_graph_materialization_matches_the_compiler() {
        use crate::verifier::{BooleanBackend, SparseProgram, Verifier};
        let source = crate::programs::aggregate::program().unwrap();
        let sparse = SparseProgram::from_rcs(
            &source,
            Profile {
                boolean: BooleanBackend::Rmfe16,
                ..Default::default()
            },
        )
        .unwrap();
        let mut expected = BTreeMap::<_, E>::new();
        for entry in sparse.tensor.iter().copied().chain(
            sparse
                .components
                .iter()
                .position(|c| c.keccak)
                .into_iter()
                .flat_map(super::super::keccak::fixed_entries),
        ) {
            *expected
                .entry((
                    entry.component,
                    entry.channel as usize,
                    entry.row,
                    entry.column,
                ))
                .or_default() += entry.value();
        }
        expected.retain(|_, value| *value != E::ZERO);
        let key = Verifier::new(sparse.compile().unwrap()).unwrap();
        let start = std::time::Instant::now();
        let entries = key.entry_slice();
        let elapsed = start.elapsed();
        assert_eq!(entries.len(), expected.len());
        for (entry, (index, value)) in entries.iter().zip(expected) {
            assert_eq!(
                (
                    entry.component,
                    entry.channel as usize,
                    entry.row,
                    entry.column
                ),
                index
            );
            assert_eq!(entry.value(), value);
        }
        let rss = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
        println!(
            "aggregate graph entries={} expansion_ms={:.3} entry_bytes={} {}",
            entries.len(),
            elapsed.as_secs_f64() * 1000.0,
            std::mem::size_of_val(entries),
            rss.lines()
                .find(|line| line.starts_with("VmHWM:"))
                .unwrap_or("peak RSS unavailable")
        );
    }
}
