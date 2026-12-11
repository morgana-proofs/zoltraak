use super::*;
use crate::transcript::{dot, eq_kernel};
use crate::verifier::{
    BooleanBackend, Component, Profile, SparseProgram, Verifier, View, shape::CHANNELS,
    tensor::Operands, tiling::Suffix,
};

enum Weights {
    Full(Vec<E>),
    Chunked(Suffix),
}
impl Weights {
    fn new(point: &[E], chunk: usize) -> Self {
        if point.len() <= 16 {
            Self::Full(eq_kernel(point))
        } else {
            Self::Chunked(Suffix::new(point, chunk))
        }
    }
    fn at(&self, i: usize) -> E {
        match self {
            Self::Full(t) => t[i],
            Self::Chunked(t) => t.fixed(i as u64, 0),
        }
    }
}

// Sparse entry scan used before introducing patch descriptions. Small axes use
// full equality tables, wide axes use chunked tables, and component weights are
// factored out of the inner loop. Also serves as the benchmark reference.
fn sparse(
    key: &Verifier,
    entries: &[Entry],
    row: impl Fn(usize, usize) -> E,
    source: &[E],
    channel: &[E],
    component: impl Fn(usize) -> E,
) -> E {
    let source = Weights::new(source, key.program.profile.chunk_bits as usize);
    let mut sums = vec![[E::ZERO; 8]; key.program.components.len()];
    for e in entries {
        let op = e.channel as usize;
        let v = row(op, e.row as usize) * source.at(e.column.map_or(1, |x| 2 * x as usize));
        sums[e.component as usize][op] += if e.value() == E::ONE {
            v
        } else {
            v * e.value()
        };
    }
    sums.iter()
        .enumerate()
        .map(|(i, s)| component(i) * dot(channel, s))
        .sum()
}

fn sparse_fresh(key: &Verifier, entries: &[Entry], q: &TemplateClaim) -> E {
    let [native, boolean, slot] = [&q.operands.native, &q.operands.boolean, &q.operands.slot]
        .map(|p| Weights::new(p, key.program.profile.chunk_bits as usize));
    let w = key.program.words();
    sparse(
        key,
        entries,
        |op, r| match op {
            0..=2 => native.at(r),
            3..=5 => boolean.at(r),
            _ => q.operands.gamma[r & ((1 << w) - 1)] * slot.at(r >> w),
        },
        &q.u,
        &q.operands.scales,
        |i| eq_index(&q.z0, i) * eq_index(&q.z, i),
    )
}

fn sparse_point(key: &Verifier, entries: &[Entry], p: &[E]) -> E {
    let (op, p) = p.split_at(3);
    let (row, p) = p.split_at(key.program.output_bits as usize);
    let (source, component) = p.split_at(1 + key.program.input_bits as usize);
    let row = Weights::new(row, key.program.profile.chunk_bits as usize);
    sparse(
        key,
        entries,
        |_, r| row.at(r),
        source,
        &eq_kernel(op),
        |i| eq_index(component, i),
    )
}

fn points(key: &Verifier) -> (Vec<E>, TemplateClaim) {
    let p = &key.program;
    let mut seed = 101u64;
    let mut take = |n: usize| {
        (0..n)
            .map(|_| {
                seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
                E::new(seed, seed.rotate_left(19))
            })
            .collect::<Vec<_>>()
    };
    (
        take(p.tensor_dimension()),
        TemplateClaim {
            identity: key.id,
            u: take(1 + p.input_bits as usize),
            z0: take(p.z()),
            z: take(p.z()),
            value: E::ZERO,
            operands: Operands {
                native: take(p.output_bits as usize),
                boolean: take(p.output_bits as usize),
                slot: take(p.slots() + 1),
                gamma: take(p.tuple_words as usize),
                scales: take(8).try_into().unwrap(),
            },
        },
    )
}

#[test]
fn both_decisions_agree_with_sparse_entries_off_cube() {
    let mut tensor = vec![];
    for (c, k) in CHANNELS.into_iter().enumerate() {
        for i in 0..5 {
            tensor.push(Entry {
                channel: k,
                component: (c % 3) as u32,
                row: if c >= 6 { 4 * (i % 3) + i % 3 } else { i * 3 },
                column: (i != 0).then_some(i),
                coefficient: if (3..6).contains(&c) {
                    [1, 0]
                } else {
                    [13 + i as u64, 2]
                },
            });
        }
    }
    tensor.extend([tensor[1], tensor[1]]);
    let key = Verifier::new(
        SparseProgram {
            profile: Profile::default(),
            entry: 0,
            input_bits: 4,
            output_bits: 4,
            tuple_words: 3,
            components: vec![
                Component {
                    view: View::Bit,
                    boolean_words: None,
                    slots: [3, 3],
                    keccak: false
                };
                3
            ],
            subcircuits: vec![],
            tensor: tensor.clone(),
        }
        .compile()
        .unwrap(),
    )
    .unwrap();
    let (point, mut fresh) = points(&key);
    fresh.value = sparse_fresh(&key, &tensor, &fresh);
    key.decide_fresh(&fresh).unwrap();
    key.decide_accumulator(&crate::verifier::Accumulator {
        program_id: key.program_id(),
        value: sparse_point(&key, &tensor, &point),
        point,
    })
    .unwrap();
    #[cfg(feature = "prover")]
    assert!(
        key.entries.get().is_none(),
        "verification expanded the prover's sparse rows"
    );
}

#[test]
fn affine_constants_leave_identical_local_maps_at_word_zero_and_four() {
    use crate::recursive_tensor::Contents;
    let mut dag = Description::new(5);
    let component = Component {
        view: View::Word,
        boolean_words: None,
        keccak: false,
        slots: [0, 0],
    };
    let blocks = [0, 4].map(|first_word| SubcircuitBlock {
        first_word,
        log_words: 0,
        bit_rows: None,
        field_rows: None,
    });
    let root = gate_matrix(
        &mut dag,
        [0, 1, 0, 4, 0],
        &component,
        blocks.iter().enumerate().map(|(i, b)| (b, (i as u32, 0))),
        vec![
            (0, 0, E::ONE),
            (1, 8, E::ONE),
            (0, 1, E::new(5, 2)),
            (1, 1, E::new(7, 9)),
        ],
    )
    .unwrap();
    let Contents::Sum(patches) = &dag.definition(root).unwrap().contents else {
        panic!()
    };
    assert_eq!(patches.len(), 3);
    assert_eq!(patches[1].tensor, patches[2].tensor);
    assert_eq!(
        dag.coefficient(root, &[0, 0, 0, 1, 0]).unwrap(),
        E::new(5, 2)
    );
    assert_eq!(
        dag.coefficient(root, &[0, 1, 0, 1, 0]).unwrap(),
        E::new(7, 9)
    );
}

#[test]
#[ignore = "optimized native verifier comparison on the two application keys"]
fn compare_application_matrices() {
    use std::{
        hint::black_box,
        time::{Duration, Instant},
    };
    fn median(mut f: impl FnMut() -> E) -> Duration {
        black_box(f());
        let mut times = (0..11)
            .map(|_| {
                let t = Instant::now();
                black_box(f());
                t.elapsed()
            })
            .collect::<Vec<_>>();
        times.sort();
        times[times.len() / 2]
    }
    let profile = Profile {
        boolean: BooleanBackend::Rmfe16,
        ..Profile::default()
    };
    for (name, source) in [
        (
            "XMSS",
            crate::programs::xmss_1_layer::program as fn() -> crate::Result<crate::Program>,
        ),
        ("aggregation", crate::programs::aggregate::program),
    ] {
        let input = SparseProgram::from_rcs(&source().unwrap(), profile).unwrap();
        let mut tensor = input.tensor.clone();
        if let Some(id) = input.components.iter().position(|c| c.keccak) {
            tensor.extend(crate::verifier::keccak::fixed_entries(id));
        }
        let start = Instant::now();
        let key = input.compile().unwrap();
        let compile = start.elapsed();
        let encoded = serde_json::to_vec(&key).unwrap();
        drop(key);
        let start = Instant::now();
        let key = Verifier::new(serde_json::from_slice(&encoded).unwrap()).unwrap();
        let load = start.elapsed();
        let (dag, _) = key.tensor_description();
        let (p, q) = points(&key);
        let fresh = || key.program().matrices.fresh(key.program(), &q).unwrap();
        let point = || key.program().matrices.evaluate(key.program(), &p).unwrap();
        assert_eq!(point(), sparse_point(&key, &tensor, &p));
        assert_eq!(fresh(), sparse_fresh(&key, &tensor, &q));
        println!(
            "{name}: {} sparse inputs, {} key bytes, {} nodes, {} patches; compile {compile:?}, load {load:?}; accumulator sparse {:?}, graph {:?}; fresh sparse {:?}, graph {:?}",
            tensor.len(),
            encoded.len(),
            dag.node_count(),
            dag.patch_count(),
            median(|| sparse_point(&key, &tensor, &p)),
            median(point),
            median(|| sparse_fresh(&key, &tensor, &q)),
            median(fresh)
        );
    }
}
