module

public import RCSModel.Accumulator.NativeRom
public import LeanVM.Protocol.Rpm.Duplex

/-! The actual accumulator's direct F calls meet the pinned shared-permutation
transfer discipline. Header/record hashes remain H calls; their deterministic
initial sponge block is handled by the transfer's hash simulator, not charged
as a random zero-capacity event. The native seed itself has zero capacity. -/
@[expose] public section
namespace RCSModel.Accumulator.NativeRom

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Rpm OracleComp OracleSpec PublicPrefix TensorSemantics

/-- Every step of the actual finite record hash chain uses H only. -/
theorem seed_hashes_only (steps : List (List Digest256 → Bytes)) (answers : List Digest256) :
    HOnly (Seed.hsRun callKeccak256 steps answers) := by
  induction steps generalizing answers with
  | nil => trivial
  | cons step steps ih =>
    simp only [Seed.hsRun]
    exact (hOnly_queryH _).bind fun _ => ih _

/-- Every native seed hash finishes before the direct F seed. Its first input
is admissible because lanes 16..24 are zero, deterministically. -/
theorem native_seed_duplex (s : Shape) (children : List FoldChild) (history : List KeccakState) :
    DuplexP ((FoldSeed.native s children).run callKeccak256 callKeccakF1600) history
      (fun seed final => seed ∈ final) := by
  unfold Seed.run
  refine ((seed_hashes_only _ _).duplexP history).bind fun answers final equal => ?_
  subst final
  exact (duplexP_queryF_bind _ _ _ _).mpr
    ⟨admissibleVm_seedInput _ _ _,fun _ => List.mem_cons_self⟩

/-- All direct F calls in the native accumulator are disciplined; this uses
neither a no-collision premise nor a restriction on adversarial child records. -/
theorem native_verifier_duplex (s : Shape) (tensor keccak : List SparseEntry) (z : Children s × Proof) :
    DuplexVm (verifier s tensor keccak z) [] := by
  rw [duplexVm_iff_duplexP]
  unfold verifier verifierComp verify
  exact (native_seed_duplex s z.1.val []).bind fun seed history member =>
    duplexP_runProof _ member _

end RCSModel.Accumulator.NativeRom
end
