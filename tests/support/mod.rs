#[cfg(not(feature = "flock"))]
use rcs::prover::{ComponentWitness, gkr::witness::CompactCircuit};

/// Evaluate residual bits through the production packed witness and the public exit map.
#[cfg(not(feature = "flock"))]
pub fn residuals(component: &rcs::Component, witness: &impl ComponentWitness) -> Vec<u8> {
    let last = component.layers.len() - 1;
    let plan = std::sync::Arc::new(rcs::prover::gkr::witness::CompiledCircuit::new(component));
    let circuit = CompactCircuit::generate(plan, &[witness.words()]);
    let mut bits = (0..component.layers[last].left.len())
        .map(|j| {
            ((circuit.operand(last, 0, 0, j) & circuit.operand(last, 0, 1, j))
                ^ circuit.operand(last, 0, 2, j)) as u8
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

#[cfg(feature = "flock")]
use rcs::prover::ComponentWitness;
#[cfg(feature = "flock")]
pub fn residuals(component: &rcs::Component, witness: &impl ComponentWitness) -> Vec<u8> {
    let witness = witness
        .words()
        .iter()
        .flat_map(|word| (0..64).map(move |bit| (word.0 >> bit & 1) as u8))
        .collect::<Vec<_>>();
    let eval = |row: &rcs::description::AffineBit, state: &[u8]| {
        row.terms
            .iter()
            .fold(row.constant as u8, |value, &i| value ^ state[i as usize])
    };
    let mut state = component
        .initial
        .iter()
        .map(|row| eval(row, &witness))
        .collect::<Vec<_>>();
    for layer in &component.layers {
        state = layer
            .left
            .iter()
            .zip(&layer.right)
            .zip(&layer.add)
            .map(|((a, b), c)| (eval(a, &state) & eval(b, &state)) ^ eval(c, &state))
            .collect();
    }
    state.extend(witness);
    component
        .residual
        .iter()
        .map(|row| eval(row, &state))
        .collect()
}
