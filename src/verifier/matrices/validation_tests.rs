use super::*;
use crate::verifier::{Profile, shape::ProgramShape};

fn shape(keccak: bool) -> ProgramShape {
    ProgramShape {
        profile: Profile::default(),
        entry: 0,
        input_bits: if keccak { 13 } else { 3 },
        output_bits: if keccak { 6 } else { 2 },
        tuple_words: if keccak { 52 } else { 2 },
        components: vec![Component {
            view: View::Bit,
            boolean_words: None,
            keccak,
            slots: [0, 1],
        }],
    }
}

fn authored(
    shape: &ProgramShape,
    channel: usize,
    source: usize,
    coefficient: E,
) -> (Description, NodeId) {
    let mut dag = Description::new(5);
    let leaf = dag.scalar(coefficient);
    let group = if channel >= 6 {
        2
    } else if channel >= 3 {
        1
    } else {
        0
    };
    let low = if group == 2 { 0 } else { shape.words() };
    let high = if group == 2 {
        shape.slots()
    } else {
        shape.output_bits as usize - shape.words()
    };
    let local = dag
        .tensor(
            vec![0, low, high, 1 + shape.input_bits as usize, 0],
            vec![Patch::new(leaf, vec![0, 0, 0, source, 0])],
        )
        .unwrap();
    let root = dag
        .tensor(
            vec![
                3,
                shape.words(),
                shape.output_bits as usize - shape.words(),
                1 + shape.input_bits as usize,
                shape.z(),
            ],
            vec![Patch::new(local, vec![channel, 0, 0, 0, 0])],
        )
        .unwrap();
    (dag, root)
}

#[test]
fn authored_graph_and_round_trip_derive_the_same_fresh_directory() -> Result<()> {
    let shape = shape(false);
    let (dag, root) = authored(&shape, 3, 2, E::ONE);
    let matrix = Matrices::from_description(&shape, dag, root)?;
    let encoded = serde_json::to_value(&matrix)?;
    assert!(encoded.get("groups").is_none());
    let restored: Matrices = serde_json::from_value(encoded)?;
    assert!(restored.prepared_groups().is_err());
    restored.validate(&shape)?;
    assert_eq!(restored.prepared_groups()?[1].len(), 1);
    let point = vec![E::new(3, 7); shape.tensor_dimension()];
    assert_eq!(
        matrix.evaluate(&shape, &point)?,
        restored.evaluate(&shape, &point)?
    );
    Ok(())
}

#[test]
fn invalid_affine_and_boolean_interpretations_reject() {
    let shape = shape(false);
    for (channel, source, value) in [(0, 3, E::ONE), (3, 2, E::new(2, 0))] {
        let (dag, root) = authored(&shape, channel, source, value);
        assert!(Matrices::from_description(&shape, dag, root).is_err());
    }
    let (dag, root) = authored(&shape, 3, 2, E::ONE);
    let matrix = Matrices::from_description(&shape, dag, root).unwrap();
    let mut changed = shape.clone();
    changed.components[0].view = View::Word;
    assert!(matrix.validate(&changed).is_err());
}

#[test]
fn keccak_compilation_binds_the_fixed_ports() -> Result<()> {
    let shape = shape(true);
    let matrix = Matrices::compile(&shape, &[], &[])?;
    matrix.validate(&shape)?;
    let encoded = serde_json::to_vec(&matrix)?;
    let restored: Matrices = serde_json::from_slice(&encoded)?;
    restored.validate(&shape)?;
    let (dag, root) = authored(&shape, 7, 0, E::ONE);
    assert!(Matrices::from_description(&shape, dag, root).is_err());
    Ok(())
}

#[test]
fn direct_keccak_ports_match_independent_sparse_oracle_and_bind_component_id() -> Result<()> {
    let mut shape = shape(true);
    shape.components.insert(
        0,
        Component {
            view: View::Bit,
            boolean_words: None,
            keccak: false,
            slots: [0, 0],
        },
    );
    let matrix = Matrices::compile(&shape, &[], &[])?;
    assert!(matrix.dag.node_count() < 100);
    let word_bits = shape.words();
    let mask = (1 << word_bits) - 1;
    let expected: BTreeMap<_, _> = super::super::keccak::fixed_entries(1)
        .into_iter()
        .map(|entry| {
            let row = entry.row as usize;
            (
                vec![
                    entry.channel as usize,
                    row & mask,
                    row >> word_bits,
                    entry.column.map_or(1, |x| 2 * x as usize),
                    entry.component as usize,
                ],
                entry.value(),
            )
        })
        .collect();
    let actual: BTreeMap<_, _> = matrix
        .dag
        .sparse_entries(matrix.root)?
        .into_iter()
        .collect();
    assert_eq!(actual, expected);

    let mut dag = matrix.dag.clone();
    let mut top = match &dag.definition(matrix.root)?.contents {
        Contents::Sum(patches) => patches.clone(),
        _ => unreachable!(),
    };
    let port = top.iter_mut().find(|patch| patch.offsets[1] == 1).unwrap();
    let local_shape = dag.axis_bits(port.tensor)?.to_vec();
    let forged_id = dag.scalar(E::new(2, 0));
    port.tensor = dag.tensor(
        local_shape,
        vec![Patch::new(forged_id, vec![0, 0, 0, 1, 0])],
    )?;
    let root = dag.tensor(dag.axis_bits(matrix.root)?.to_vec(), top)?;
    assert!(
        matches!(Matrices::from_description(&shape,dag,root),Err(Error::Description(error)) if error.contains("fixed Keccak matrix"))
    );
    Ok(())
}

#[test]
fn forged_keccak_word_is_rejected_with_a_complete_port_directory() -> Result<()> {
    let shape = shape(true);
    let matrix = Matrices::compile(&shape, &[], &[])?;
    let mut dag = matrix.dag.clone();
    let mut patches = match &dag.definition(matrix.root)?.contents {
        Contents::Sum(patches) => patches.clone(),
        _ => unreachable!(),
    };
    let port = &mut patches[0];
    port.tensor = dag.tensor(dag.axis_bits(port.tensor)?.to_vec(), vec![])?;
    let root = dag.tensor(dag.axis_bits(matrix.root)?.to_vec(), patches)?;
    assert!(
        matches!(Matrices::from_description(&shape,dag,root),Err(Error::Description(error)) if error.contains("fixed Keccak matrix"))
    );
    Ok(())
}

#[test]
fn top_level_placement_and_local_shape_are_validated() -> Result<()> {
    let shape = shape(false);
    let (mut dag, root) = authored(&shape, 3, 2, E::ONE);
    let parent_shape = dag.axis_bits(root)?.to_vec();
    let Contents::Sum(patches) = &dag.definition(root)?.contents else {
        unreachable!()
    };
    let patch = patches[0].clone();
    let duplicate = dag.tensor(parent_shape.clone(), vec![patch.clone(), patch.clone()])?;
    assert!(Matrices::from_description(&shape, dag.clone(), duplicate).is_err());
    let mut weighted = patch.clone();
    weighted.coefficient = [2, 0];
    let weighted_root = dag.tensor(parent_shape.clone(), vec![weighted])?;
    assert!(Matrices::from_description(&shape, dag.clone(), weighted_root).is_err());
    let narrow = dag.tensor(vec![0, 0, 0, 0, 0], vec![])?;
    let mut wrong_shape = patch;
    wrong_shape.tensor = narrow;
    let narrow_root = dag.tensor(parent_shape, vec![wrong_shape])?;
    assert!(Matrices::from_description(&shape, dag, narrow_root).is_err());
    Ok(())
}

#[test]
fn wire_format_rejects_a_redundant_fresh_directory() -> Result<()> {
    let shape = shape(false);
    let (dag, root) = authored(&shape, 3, 2, E::ONE);
    let matrix = Matrices::from_description(&shape, dag, root)?;
    let mut encoded = serde_json::to_value(&matrix)?;
    encoded["groups"] = serde_json::json!([]);
    assert!(serde_json::from_value::<Matrices>(encoded).is_err());
    Ok(())
}

#[test]
fn port_coefficients_keep_the_full_extension_field_contract() -> Result<()> {
    let shape = shape(false);
    let (dag, root) = authored(&shape, 7, 0, E::new(7, 19));
    Matrices::from_description(&shape, dag, root)?;
    Ok(())
}
