use rcs::{
    Verifier,
    dsl::{Builder, Program as DslProgram, Subcircuit},
    verifier::{Profile, Program},
};

fn application() -> DslProgram {
    let mut builder = Builder::new(4);
    let boolean = builder.subcircuit(
        &Subcircuit::word_and(),
        &[builder.input(0), builder.input(1)],
    )[0];
    let native = builder.mul64(builder.input(2), builder.input(3));
    DslProgram::compile(0, vec![builder.finish(&[boolean, native])]).unwrap()
}

fn key() -> Program {
    Program::from_rcs(&application().source, Profile::default()).unwrap()
}

#[test]
fn serialized_key_contains_only_the_graph_and_shape() {
    let program = key();
    let wire = serde_json::to_value(&program).unwrap();
    assert!(wire.get("profile").is_some());
    assert!(wire.get("components").is_some());
    assert!(wire.get("tensor").is_none());
    assert!(wire.get("subcircuits").is_none());
    let matrices = wire["matrices"].as_object().unwrap();
    assert_eq!(matrices.len(), 2);
    assert!(matrices.contains_key("dag"));
    assert!(matrices.contains_key("root"));
    let restored: Program = serde_json::from_value(wire.clone()).unwrap();
    assert_eq!(serde_json::to_value(&restored).unwrap(), wire);
    let original = Verifier::new(program).unwrap();
    let restored = Verifier::new(restored).unwrap();
    assert_eq!(original.program_id(), restored.program_id());
    let (description, root) = original.tensor_description();
    let (roundtrip, roundtrip_root) = restored.tensor_description();
    assert_eq!(
        description.sparse_entries(root).unwrap(),
        roundtrip.sparse_entries(roundtrip_root).unwrap()
    );
}

#[test]
fn graph_coefficients_are_bound_into_the_program_domain() {
    let program = key();
    let mut wire = serde_json::to_value(&program).unwrap();
    let nodes = wire["matrices"]["dag"]["nodes"].as_array_mut().unwrap();
    let scalar = nodes
        .iter_mut()
        .filter_map(|node| {
            node["contents"]
                .get_mut("Scalar")
                .and_then(serde_json::Value::as_array_mut)
        })
        .find(|scalar| scalar[0] != 0 && scalar[0] != 1)
        .expect("the bit-addressed call port has a nonunit field coefficient");
    let replacement = if scalar[0] == 3 && scalar[1] == 0 {
        5
    } else {
        3
    };
    scalar[0] = replacement.into();
    scalar[1] = 0.into();
    let altered: Program = serde_json::from_value(wire).unwrap();
    assert_ne!(
        Verifier::new(program).unwrap().program_id(),
        Verifier::new(altered).unwrap().program_id()
    );
}

#[test]
fn authored_graph_structure_is_bound_even_when_coefficients_match() {
    let program = key();
    let mut wire = serde_json::to_value(&program).unwrap();
    let root = wire["matrices"]["root"].as_u64().unwrap() as usize;
    let patches = wire["matrices"]["dag"]["nodes"][root]["contents"]["Sum"]
        .as_array_mut()
        .unwrap();
    assert!(patches.len() > 1);
    patches.reverse();
    let root = serde_json::from_value(wire["matrices"]["root"].take()).unwrap();
    let description = serde_json::from_value(wire["matrices"]["dag"].take()).unwrap();
    let reordered = Program::from_graph(program.shape.clone(), description, root).unwrap();
    let original = Verifier::new(program).unwrap();
    let reordered = Verifier::new(reordered).unwrap();
    assert_ne!(original.program_id(), reordered.program_id());
    let (a, ra) = original.tensor_description();
    let (b, rb) = reordered.tensor_description();
    assert_eq!(a.sparse_entries(ra).unwrap(), b.sparse_entries(rb).unwrap());
    for seed in [3, 17, 53] {
        let point: Vec<Vec<_>> = a
            .axis_bits(ra)
            .unwrap()
            .iter()
            .enumerate()
            .map(|(axis, &bits)| {
                (0..bits)
                    .map(|i| rcs::E::new(seed + (7 * axis + i) as u64, 5))
                    .collect()
            })
            .collect();
        let point: Vec<_> = point.iter().map(Vec::as_slice).collect();
        assert_eq!(
            a.evaluate(ra, &point).unwrap(),
            b.evaluate(rb, &point).unwrap()
        );
    }
}

#[test]
fn old_sparse_key_payloads_are_rejected() {
    let wire = serde_json::to_value(key()).unwrap();
    let mut old = wire.clone();
    let fields = old.as_object_mut().unwrap();
    fields.remove("matrices");
    fields.insert("tensor".into(), serde_json::json!([]));
    assert!(serde_json::from_value::<Program>(old).is_err());
    for field in ["tensor", "subcircuits"] {
        let mut ambiguous = wire.clone();
        ambiguous
            .as_object_mut()
            .unwrap()
            .insert(field.into(), serde_json::json!([]));
        assert!(serde_json::from_value::<Program>(ambiguous).is_err());
    }
}

#[cfg(feature = "prover")]
#[test]
fn fresh_and_accumulated_claims_survive_key_serialization() {
    use rcs::verifier::{FoldChild, pack_frames};
    let application = application();
    let program = Program::from_rcs(&application.source, Profile::default()).unwrap();
    let restored: Program = serde_json::from_slice(&serde_json::to_vec(&program).unwrap()).unwrap();
    let original = Verifier::new(program).unwrap();
    let restored = Verifier::new(restored).unwrap();
    let args = [0x1234, 0xabcd, 11, 13];
    let run = application
        .run(0, &args, |_, _, _, _| unreachable!())
        .unwrap();
    let statement = rcs::Statement {
        counts: vec![1],
        public_input: [&args[..], &run.outputs].concat(),
        initial_ram: vec![],
        final_ram: vec![],
        read_once: vec![],
        log_inv_rate: 1,
    };
    let (header, words) = pack_frames(original.program(), &run.frames, vec![]).unwrap();
    let proof = original.prove(&statement, &header, &words).unwrap();
    restored.verify(&statement, &header, &proof).unwrap();
    let restored_proof = restored.prove(&statement, &header, &words).unwrap();
    original
        .verify(&statement, &header, &restored_proof)
        .unwrap();
    let fresh = original
        .child_obligations(&statement, &header, &proof)
        .unwrap();
    restored.decide_fresh(&fresh.tensor).unwrap();
    let children = [FoldChild {
        inherited: original.empty_matrix_pair().unwrap(),
        fresh,
    }];
    let proof = original.prove_child_fold(&children).unwrap();
    let accumulated = restored.fold_children(&children, &proof).unwrap();
    assert_eq!(
        original.fold_children(&children, &proof).unwrap(),
        accumulated
    );
    original.decide_pair(&accumulated).unwrap();
    restored.decide_pair(&accumulated).unwrap();
    let restored_fold = restored.prove_child_fold(&children).unwrap();
    let restored_accumulated = original.fold_children(&children, &restored_fold).unwrap();
    restored.decide_pair(&restored_accumulated).unwrap();
}
