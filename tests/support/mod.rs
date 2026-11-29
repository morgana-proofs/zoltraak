use rcs::prover::{ComponentWitness, gkr::witness::PackedCircuit};

/// Evaluate residual bits through the production packed witness and the public exit map.
pub fn residuals(component: &rcs::Component, witness: &impl ComponentWitness) -> Vec<u8> {
    let last = component.layers.len() - 1;
    let plan = std::sync::Arc::new(rcs::prover::gkr::witness::CompiledCircuit::new(
        component,
        component.layers.len(),
    ));
    let circuit = PackedCircuit::generate(plan, &[witness.words()]);
    let mut bits = (0..component.layers[last].left.len())
        .map(|j| {
            ((circuit.operand(last, 0, 0, j)[0] & circuit.operand(last, 0, 1, j)[0])
                ^ circuit.operand(last, 0, 2, j)[0]) as u8
                & 1
        })
        .collect::<Vec<_>>();
    bits.extend(
        witness
            .words()
            .iter()
            .flat_map(|w| (0..64).map(move |b| (w.0 >> b & 1) as u8)),
    );
    component
        .residual
        .iter()
        .map(|row| {
            row.terms
                .iter()
                .fold(row.constant as u8, |a, &j| a ^ bits[j as usize])
        })
        .collect()
}
