//! Execution IOP in transcript order. An accepted reduction authenticates the
//! witness and returns a single obligation on the fixed program tensor.
use super::Verification;
use std::ops::ControlFlow::Continue;
use super::{
    keccak, opening,
    protocol::{CommitmentTranscript, Scalar, StackOpening, Transcript},
    quadratic,
    round_matrix::Projections,
    shape::Shape,
    sumcheck,
    tensor::TemplateClaim,
    tiling::LocalPoint,
};
use crate::{transcript::eq_index};

pub(super) fn reduce<T: CommitmentTranscript>(
    transcript: &mut T,
    shape: &Shape,
    lanes: T::Lanes,
    projections: &mut Projections<T>,
) -> Verification<TemplateClaim<T::F>> {
    let (claim, opening) = reduce_to_opening(transcript, shape, lanes, projections)?;
    #[cfg(feature = "profile-verifier")]
    let _pcs = tracing::info_span!("Verify WHIR opening").entered();
    transcript.open_stack(opening)?;
    Continue(claim)
}

/// Decode and check the IOP up to the ring switch. A standalone verifier always
/// discharges this opening before returning its fixed-matrix obligation.
pub(super) fn reduce_to_opening<T: CommitmentTranscript>(
    transcript: &mut T,
    shape: &Shape,
    lanes: T::Lanes,
    projections: &mut Projections<T>,
) -> Verification<(TemplateClaim<T::F>, StackOpening<T>)> {
    let root =
        transcript.commit_stack(shape.stack, shape.statement.log_inv_rate as usize, lanes)?;
    let ood = transcript.read_ood(shape.stack)?;
    let prefix = keccak::read(transcript, shape, projections)?;
    if let Some(replay) = &mut projections.trace {
        replay.output.prefix_end = replay.position(transcript);
    }
    let gates = quadratic::reduce(transcript, shape, prefix, projections)?;
    let contraction = contract(
        transcript,
        shape,
        gates.value,
        gates.y,
        gates.z0,
        gates.operands,
    )?;
    let witness = opening::reduce(
        transcript,
        shape,
        &contraction.witness_point,
        contraction.witness_value,
        gates.endpoints,
        projections.trace.as_mut().map(|replay| &mut *replay.output),
    )?;
    Continue((
        contraction.tensor,
        StackOpening {
            root,
            ood,
            stack: shape.stack,
            rate: shape.statement.log_inv_rate as usize,
            lanes,
            witness,
        },
    ))
}

struct Contraction<F> {
    tensor: TemplateClaim<F>,
    witness_point: LocalPoint<F>,
    witness_value: F,
}

/// Contract the eight channels against their operand weights. Coordinate zero
/// of `source` selects the ordinary witness or the virtual affine column.
fn contract<T: Transcript>(
    t: &mut T,
    shape: &Shape,
    target: T::F,
    instances: Vec<T::F>,
    gate_components: Vec<T::F>,
    operands: super::tensor::Operands<T::F>,
) -> Verification<Contraction<T::F>> {
    let check = sumcheck::verify(t, target, 1 + shape.x() + shape.z(), 2)?;
    let mut source = check.point;
    let components = source.split_off(1 + shape.x());
    let matrix = t.next_scalar()?;
    let witness = t.next_scalar()?;
    let affine = source[0];
    let active = shape.support(&instances, &components);
    t.check_equal(
        check.value,
        matrix * ((T::F::ONE + affine) * witness + affine * eq_index(&source[1..], 0) * active),
        "tiled universal affine contraction",
    )?;
    let point = LocalPoint {
        a: source[1..].to_vec(),
        y: instances,
        z: components.clone(),
    };
    let claim = TemplateClaim {
        identity: shape.key.id,
        operands,
        u: source,
        z0: gate_components,
        z: components,
        value: matrix,
    };
    Continue(Contraction {
        tensor: claim,
        witness_point: point,
        witness_value: witness,
    })
}
