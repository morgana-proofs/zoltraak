use crate::{F64, State, protocol};
use verifier::{Digest, Proof};

pub struct Cache {
    pub witness: donor::Witness,
    pub committed: Vec<F64>,
    pub shape: donor::Shape,
}
impl Cache {
    pub fn generate(inputs: &[State], depth: usize) -> Self {
        let _span = tracing::info_span!("LeanVM witness").entered();
        let shape = donor::Shape::new(inputs.len(), depth);
        let mut committed = primitives::uninit_vec(1 << shape.stack_log());
        let witness = donor::Witness::generate(shape, inputs, &mut committed);
        Self {
            witness,
            shape,
            // SAFETY: the upstream generator initializes the entire committed column.
            committed: unsafe { primitives::assume_init_vec(committed) },
        }
    }
}

pub fn prove(cache: &Cache, outputs: &[State], statement: Digest) -> Proof {
    let mut ps = protocol::transcript(&protocol::lean_label(cache.shape.depth()), statement);
    let output = protocol::bind_output(&mut ps, outputs);
    tracing::info_span!("LeanVM reduction")
        .in_scope(|| cache.witness.prove(&mut ps, &cache.committed, &output));
    ps.into_proof()
}

pub fn verify(
    inputs: &[State],
    outputs: &[State],
    proof: &Proof,
    depth: usize,
) -> Result<(), String> {
    use verifier::transcript::Transcript;
    let statement = protocol::fixture_digest(inputs, outputs);
    let mut tr = Transcript::new(
        proof,
        Digest(keccak256::hash(&protocol::lean_label(depth))),
        statement,
        true,
    );
    let output = crate::verify::output_claim(&mut tr, outputs)?;
    let shape = donor::Shape::new(inputs.len(), depth);
    let scalar_point = output
        .instance
        .iter()
        .copied()
        .map(crate::scalar)
        .collect::<Vec<_>>();
    let lanes = output.lanes.map(crate::scalar);
    let opened = verifier::keccak::verify_keccak(
        &mut tr,
        verifier::keccak::KeccakShape {
            log_steps: shape.n_log(),
            depth,
        },
        &scalar_point,
        &lanes,
    )
    .map_err(|e| format!("{e:?}"))?;
    // The standalone oracle boundary is evaluated independently, in the
    // portable verifier field, rather than trusting the prover's column.
    let mut scalar_states = inputs.to_vec();
    let segments = 24 / depth;
    let mut committed = vec![verifier::K(0); 1 << shape.stack_log()];
    for segment in 0..segments {
        if segment > 0 {
            for state in &mut scalar_states {
                crate::verify::advance_rounds(state, depth * (segment - 1), depth);
            }
        }
        let mut pad = [0; 25];
        crate::verify::advance_rounds(&mut pad, 0, depth * segment);
        for lane in 0..25 {
            for i in 0..shape.n() {
                committed[(segment * 25 + lane) * shape.n() + i] =
                    verifier::K(scalar_states.get(i).unwrap_or(&pad)[lane]);
            }
        }
    }
    if let Some((point, value)) = opened.outputs
        && verifier::multilinear::multilinear_eval(&committed, &point)
            .map_err(|e| format!("{e:?}"))?
            != value
    {
        return Err("LeanVM output oracle".into());
    }
    let (point, slices) = opened.inputs;
    let weights = verifier::multilinear::eq_kernel(&point);
    let mut expected = [verifier::E::new(0, 0); 64];
    for (word, &weight) in committed.iter().zip(&weights) {
        let mut bits = word.0;
        while bits != 0 {
            expected[bits.trailing_zeros() as usize] += weight;
            bits &= bits - 1;
        }
    }
    if expected.as_slice() != slices {
        return Err("LeanVM input oracle".into());
    }
    tr.finish().map_err(|e| format!("{e:?}"))
}
