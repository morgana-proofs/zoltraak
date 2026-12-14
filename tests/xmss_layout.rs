#![cfg(feature = "prover")]
#[path = "../examples/support/xmss_fixture.rs"]
mod fixture;
#[path = "../examples/programs/mod.rs"]
mod programs;

use rcs::programs::xmss_1_layer::XmssLayout::{self, Original, Shared, Wide};
use rcs::verifier::{BooleanBackend, Profile, Program, Verifier};

#[test]
fn standalone_uses_the_largest_block_to_select_a_layout() {
    assert_eq!(XmssLayout::for_batch(0), Original);
    // 1,311 signatures introduce a 131,072-row Keccak block. The short
    // sponge first has enough calls to match it at 1,425 signatures.
    assert_eq!(XmssLayout::for_batch(1310), Shared);
    assert_eq!(XmssLayout::for_batch(1311), Original);
    assert_eq!(XmssLayout::for_batch(1424), Original);
    assert_eq!(XmssLayout::for_batch(1425), Shared);
    assert_eq!(XmssLayout::for_batch(169), Original);
    assert_eq!(XmssLayout::for_batch(1300), Shared);
    assert_eq!(XmssLayout::for_batch(1400), Original);
}

#[test]
fn sharing_preserves_the_statement_and_binds_the_aliases() {
    parallel::set_num_threads(4);
    let app = programs::xmss_single::program().unwrap();
    let (claims, sigs): (Vec<_>, Vec<_>) = fixture::batch_from(9, 169).into_iter().unzip();
    // Counts of matched short, full and unmatched sparse calls. In particular
    // 7 aligns perfectly and 169 needs a sparse block without an alias.
    for (n, short, full, sparse) in [
        (0, 0, 0, 0),
        (1, 68, 0, 0),
        (3, 260, 8, 0),
        (7, 644, 56, 0),
        (169, 4, 0, 512),
    ] {
        let solve = |layout| {
            app.solve_with_layout(&claims[..n], &sigs[..n], layout)
                .unwrap()
        };
        let (statement, base, dense) = solve(Original);
        let (raw, frames) = app.solve_frames(&claims[..n], &sigs[..n]).unwrap();
        let (_, reference) =
            rcs::verifier::pack_frames(app.verifier.program(), &frames, vec![]).unwrap();
        assert_eq!(statement, raw);
        assert!(dense == reference);
        let (_, _, automatic) = app.solve(&claims[..n], &sigs[..n]).unwrap();
        if n == 0 || n == 169 {
            assert!(automatic == dense);
        } else {
            assert!(automatic.len() < dense.len());
        }
        for layout in [Shared, Wide] {
            let (st, mut header, words) = solve(layout);
            assert_eq!(st, statement);
            assert_eq!(
                dense.len() - words.len(),
                46 * short + 33 * full + 13 * sparse
            );
            if layout == Wide {
                assert_eq!(header.word_bits, base.word_bits);
            } else {
                assert_eq!(
                    header.word_bits,
                    words.len().next_power_of_two().ilog2() as u8
                );
                if n == 7 {
                    assert!(header.word_bits < base.word_bits);
                }
                if XmssLayout::for_batch(n) == Shared {
                    assert!(words == automatic);
                }
            }
            let proof = app.verifier.prove(&st, &header, &words).unwrap();
            app.verifier.verify(&st, &header, &proof).unwrap();
            if n == 7 {
                // The two last tiles are aligned one-lane aliases in the same
                // block. Redirect one to the other without changing its shape.
                let last = header.tiles.len() - 1;
                let other = header.tiles[last - 1];
                let alias = &mut header.tiles[last];
                assert_eq!(alias.instance_bits, other.instance_bits);
                let lane = |offset: u64| {
                    let start = offset as usize / 64;
                    &words[start..start + (1 << other.instance_bits)]
                };
                assert_ne!(lane(alias.source_offset), lane(other.source_offset));
                alias.source_offset = other.source_offset;
                assert!(app.verifier.verify(&st, &header, &proof).is_err());
                // A fresh transcript binds the redirected header too. Its
                // altered Keccak inputs must still fail the circuit checks.
                let wrong = app.verifier.prove_owned(&st, &header, words).unwrap();
                assert!(app.verifier.verify(&st, &header, &wrong).is_err());
            }
        }
    }
}

#[test]
fn ordinary_boolean_checks_accept_the_same_shared_table() {
    parallel::set_num_threads(4);
    let mut app = programs::xmss_single::program().unwrap();
    let (claims, sigs): (Vec<_>, Vec<_>) = fixture::batch_from(5, 3).into_iter().unzip();
    let (statement, _, reference) = app.solve_with_layout(&claims, &sigs, Shared).unwrap();
    let profile = Profile {
        boolean: BooleanBackend::Ordinary,
        ..Default::default()
    };
    app.verifier = Verifier::new(Program::from_rcs(&app.program.source, profile).unwrap()).unwrap();
    for layout in [Shared, Wide] {
        let (st, header, words) = app.solve_with_layout(&claims, &sigs, layout).unwrap();
        assert_eq!(st, statement);
        assert!(words == reference);
        let proof = app.verifier.prove_owned(&st, &header, words).unwrap();
        app.verifier.verify(&st, &header, &proof).unwrap();
    }
}
