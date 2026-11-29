use crate::{
    Args,
    measure::{self, Clock, Stages},
};
use serde_json::json;

fn stable_witness(
    shape: leanvm_stable_keccak::Shape,
    inputs: &[[u64; 25]],
) -> (
    leanvm_stable_keccak::Witness,
    Vec<stable_primitives::field::F64>,
) {
    let mut committed = vec![stable_primitives::field::F64::ZERO; 1 << shape.stack_log()];
    let witness = leanvm_stable_keccak::Witness::generate(shape, inputs, &mut committed);
    (witness, committed)
}

fn experimental_witness(
    shape: donor::Shape,
    inputs: &[[u64; 25]],
) -> (donor::Witness, Vec<primitives::field::F64>) {
    let mut committed = primitives::uninit_vec::<primitives::field::F64>(1 << shape.stack_log());
    let witness = donor::Witness::generate(shape, inputs, &mut committed);
    // SAFETY: the upstream generator initializes every word, including spare slots.
    let committed = unsafe { primitives::assume_init_vec(committed) };
    (witness, committed)
}

macro_rules! backend {
    ($name:ident,$primitive:ident,$gkr:ident,$generate:ident) => {
        pub fn $name(a: &Args) -> serde_json::Value {
            use $primitive as p;
            use $gkr as g;
            use p::field::{F64,F128};
            let inputs=crate::inputs(a);let outputs=crate::outputs(&inputs);
            let mut padding=[0u64;25];keccak256::keccak_f(&mut padding);
            let shape=g::Shape::new(a.count,a.depth);
            let label=format!("leanvm-validation/keccak/{}/{}/{}",a.count,a.depth,a.seed);
            let (out,timings)=measure::run(a.repeats,|| {
                let clock=Clock::start();
                let (witness,committed)=$generate(shape,&inputs);
                let prepare=clock.elapsed();
                let mut ps=p::transcript::ProverState::from_label(label.as_bytes());
                let clock=Clock::start();
                ps.grind(leanvm_verifier::grinding_bits(shape.n_log() as u128));
                let instance=ps.sample_vec(shape.n_log());
                let weights=p::multilinear::eq_table(&instance);
                let mut lanes=[F128::ZERO;25];
                for (i,&weight) in weights.iter().enumerate() {
                    let output=outputs.get(i).unwrap_or(&padding);
                    for j in 0..25 {lanes[j]+=weight.mul_base(F64(output[j]));}
                }
                ps.add_scalars(&lanes);
                let output=g::OutputClaim {instance,lanes};
                let claim=clock.elapsed();
                let clock=Clock::start();
                let _=witness.prove(&mut ps,&committed,&output);
                let core=clock.elapsed();
                let mut stages=Stages::new();stages.insert("prepare_witness",prepare);
                stages.insert("output_claim",claim);stages.insert("core_reduction",core);
                ((ps.into_proof(),committed),stages)
            },|pair: &(rcs::Proof,Vec<F64>)| {
                let (proof,committed)=pair;
                for (i,input) in inputs.iter().enumerate() {
                    for lane in 0..25 {assert_eq!(committed[lane*shape.n()+i].0,input[lane]);}
                }
                let mut transcript=rcs::transcript::ProofTranscript::new(proof,rcs::Digest(keccak256::hash(label.as_bytes())),rcs::Digest([0;32]),true);
                transcript.grind_check(leanvm_verifier::grinding_bits(shape.n_log() as u128)).unwrap();
                let instance=transcript.samples(shape.n_log());
                let weights=p::multilinear::eq_table(&instance.iter().map(|v| F128::new(v.c0,v.c1)).collect::<Vec<_>>());
                let output=transcript.next_scalars(25).unwrap();
                for j in 0..25 {
                    let expected=weights.iter().enumerate().map(|(i,&w)| w.mul_base(F64(outputs.get(i).unwrap_or(&padding)[j]))).sum::<F128>();
                    assert_eq!(output[j],rcs::E::new(expected.c0,expected.c1));
                }
                let shape_v=leanvm_verifier::keccak::KeccakShape {log_steps:shape.n_log(),depth:a.depth};
                let openings=leanvm_verifier::keccak::verify_keccak(&mut transcript,shape_v,&instance,&output).unwrap();
                if let Some((point,value))=openings.outputs {
                    let point=point.iter().map(|v| F128::new(v.c0,v.c1)).collect::<Vec<_>>();
                    let expected=p::multilinear::mle_eval(committed,&point);
                    assert_eq!(value,rcs::E::new(expected.c0,expected.c1));
                }
                let (point,slices)=openings.inputs;
                let weights=p::multilinear::eq_table(&point.iter().map(|v| F128::new(v.c0,v.c1)).collect::<Vec<_>>());
                let mut expected=[F128::ZERO;64];
                for (&word,&weight) in committed.iter().zip(&weights) {
                    let mut bits=word.0;
                    while bits!=0 {expected[bits.trailing_zeros() as usize]+=weight;bits&=bits-1;}
                }
                assert_eq!(slices,expected.into_iter().map(|v| rcs::E::new(v.c0,v.c1)).collect::<Vec<_>>());
                transcript.finish().unwrap();
            });
            json!({"scope":"Keccak-f[1600] oracle reduction; witness and output claim separate; PCS excluded",
                "fixture_hash":crate::data_hash(&inputs),"live_instances":a.count,"logical_instances":shape.n(),
                "depth":a.depth,"segments":shape.segments(),"committed_words":1usize<<shape.stack_log(),
                "and_positions_per_instance":24*1600,
                "proof_bytes":out.0.to_bytes().len(),"proof_hash":crate::proof_hash(&out.0),"timings":timings,"verified":true})
        }
    }
}

backend!(
    stable,
    stable_primitives,
    leanvm_stable_keccak,
    stable_witness
);
backend!(experimental, primitives, donor, experimental_witness);
