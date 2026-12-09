//! Paired wall-clock comparison of the standalone XMSS witness generators.
//! xmss_witness [--interpreter | --grouped | --grouped-prove | --packed | --prove] SIGNATURES THREADS [FIXTURES=12] [PAIRS=8] [FIRST_OFFSET=51]
//! Use --emit-rust to regenerate the bounded signature witness functions.
#[path = "../support/xmss_fixture.rs"]
mod fixture;

use serde_json::json;
use std::{hint::black_box, time::Instant};

#[global_allocator]
static ALLOC: allocator::Jemalloc = allocator::Jemalloc;

fn timed<T>(f: impl FnOnce() -> T) -> u64 {
    let start = Instant::now();
    let witness = black_box(f());
    let ns = start.elapsed().as_nanos() as u64;
    drop(witness);
    ns
}

fn timed_proof(
    verifier: &rcs::Verifier,
    warmup: bool,
    solve: impl FnOnce() -> (rcs::Statement, rcs::verifier::Header, Vec<u64>),
) -> u64 {
    let start = Instant::now();
    let (st, header, words) = solve();
    let proof = black_box(verifier.prove_owned(&st, &header, words).unwrap());
    let ns = start.elapsed().as_nanos() as u64;
    if warmup {
        assert!(verifier.verify(&st, &header, &proof));
    }
    ns
}

pub fn run(
    definition: impl FnOnce() -> rcs::Result<rcs::programs::xmss_1_layer::XmssProgram>,
    build: impl FnOnce() -> rcs::Result<rcs::programs::xmss_1_layer::XmssProgram>,
    component_names: &[&str],
) {
    if std::env::args().nth(1).as_deref() == Some("--emit-rust") {
        print!(
            "{}",
            definition()
                .unwrap()
                .signature_witness_source()
                .unwrap()
        );
        return;
    }
    let mut args = std::env::args().skip(1).peekable();
    let phase = args.next_if(|s| s.starts_with("--")).unwrap_or_default();
    assert!(matches!(
        phase.as_str(),
        "" | "--interpreter" | "--grouped" | "--grouped-prove" | "--packed" | "--prove"
    ));

    let mut args = args.map(|v| v.parse::<usize>().unwrap());
    let count = args.next().expect("signature count");
    let threads = args.next().expect("thread count");
    let fixtures = args.next().unwrap_or(12);
    let pairs = args.next().unwrap_or(8);
    let first = args.next().unwrap_or(51);
    assert!(args.next().is_none() && fixtures > 0 && pairs > 0 && pairs % 2 == 0);
    parallel::set_num_threads(threads);
    parallel::init();
    let dsl = build().unwrap();
    let grouped = matches!(phase.as_str(), "--grouped" | "--grouped-prove")
        .then(|| dsl.prepare_grouped().unwrap());
    let (baseline_program, baseline_verifier) = (&dsl.program.source, &dsl.verifier);
    let widths = |p: &rcs::Program| {
        p.components
            .iter()
            .map(|c| c.witness_words)
            .collect::<Vec<_>>()
    };
    let rows = |p: &rcs::Program| {
        p.components
            .iter()
            .map(|c| c.local_r1cs().map(|rows| rows.left.len()))
            .collect::<Vec<_>>()
    };
    let mut measurements = Vec::new();
    let mut shapes = Vec::new();
    for f in 0..fixtures {
        let offset = first + f * (count + 1);
        let (claims, sigs): (Vec<_>, Vec<_>) =
            fixture::batch_from(offset, count).into_iter().unzip();
        let a = || {
            if grouped.is_some() {
                dsl.solve_frames(&claims, &sigs)
            } else {
                dsl.solve_frames_interpreted(&claims, &sigs)
            }
            .unwrap()
        };
        let b = || {
            if let Some(grouped) = &grouped {
                grouped.solve_frames(&claims, &sigs)
            } else {
                dsl.solve_frames(&claims, &sigs)
            }
            .unwrap()
        };
        let (st_a, fa) = a();
        let (st_b, fb) = b();
        assert_eq!(st_a, st_b);
        assert_eq!(fa, fb);
        let keccak = dsl
            .program
            .source
            .components
            .iter()
            .position(|c| c.is_keccak())
            .unwrap();
        if f == 0 {
            for (v, frames) in [(baseline_verifier, &fa), (&dsl.verifier, &fb)] {
                let (h, w) = rcs::verifier::pack_frames(v.program(), frames, vec![]).unwrap();
                shapes.push(json!({"occupied_words":w.len(), "word_bits":h.word_bits}));
            }
        }
        assert_eq!(fa[keccak].len(), 100 * count);
        drop((fa, fb));
        let pack = |(st, frames): (rcs::Statement, Vec<Vec<Vec<u64>>>)| {
            let (header, words) =
                rcs::verifier::pack_frames(dsl.verifier.program(), &frames, vec![]).unwrap();
            (st, header, words)
        };
        let measure = |warmup, solve: &dyn Fn() -> (rcs::Statement, Vec<Vec<Vec<u64>>>)| match phase
            .as_str()
        {
            "--packed" => timed(|| pack(solve())),
            "--prove" | "--grouped-prove" => timed_proof(&dsl.verifier, warmup, || pack(solve())),
            _ => timed(solve),
        };
        let measure_current = |warm| measure(warm, &a);
        let measure_dsl = |warm| measure(warm, &b);
        if f % 2 == 0 {
            measure_current(true);
            measure_dsl(true);
        } else {
            measure_dsl(true);
            measure_current(true);
        }
        let mut samples = Vec::with_capacity(pairs);
        for i in 0..pairs {
            let current_first = (f + i) % 2 == 0;
            let (current_ns, dsl_ns) = if current_first {
                (measure_current(false), measure_dsl(false))
            } else {
                let d = measure_dsl(false);
                (measure_current(false), d)
            };
            samples.push(
                json!({"current_first":current_first, "current_ns":current_ns, "dsl_ns":dsl_ns}),
            );
        }
        measurements.push(json!({"offset":offset,"counts":st_a.counts,"samples":samples}));
    }
    println!(
        "{}",
        json!({"scheme":"xmss_1_layer","baseline":if grouped.is_some() {"compiled"} else {"interpreted"},"candidate":if grouped.is_some() {"compiled grouped"} else {"compiled"},"signatures":count,"threads":threads,"phase":phase.strip_prefix("--").unwrap_or("frames"),"components":component_names,
        "current_widths":widths(baseline_program),"dsl_widths":widths(&dsl.program.source),
        "current_rows":rows(baseline_program),"dsl_rows":rows(&dsl.program.source),
        "current_shape":shapes[0],"dsl_shape":shapes[1],"fixtures":measurements})
    );
}
