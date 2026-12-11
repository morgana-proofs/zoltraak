module

public import RCSModel.Soundness.KeccakReceiptMatrix
public import RCSModel.Soundness.GateCube

/-! Specialization to the exact row weight of a live ordinary/Keccak cube
query. The implicit Keccak receive occupies slot zero of channel seven. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakEndpoints

open LeanVM.Parameters LeanVM.Protocol.Verifier RCSModel.Standalone RCSModel.R1CSKeccakPermCS
open RCSModel.Extraction.PermCS.NativeAgreement

theorem receipt_channel {s : Standalone.Layout} (valid : s.valid=true) (key : s.key.admissible=true)
    (w : Nat → UInt64) {id : Nat} {c : Component} {n : UInt32} (active : KeccakOutput.Active s id c n)
    (y : Fin (2^s.header.instanceBits.toNat)) (z ch a t : Nat) (gamma : List E) :
    ((keccakEntries id).map (weighted (GateCube.rowWeight s z ch a t gamma) (GateCube.scalar s w y))).sum =
      if id=z ∧ ch=7 ∧ t=0 then
        ∑ j : Fin s.key.tupleWords, gamma.getD j.val 0 * word_to_F128 (receipt s w id y j)
      else 0 := by
  unfold GateCube.scalar
  rw [receipt_matrix valid key w active y.val y.isLt]
  have bounded (j : Fin s.key.tupleWords) : j.val < 2^(log2Ceil s.key.tupleWords) :=
    j.isLt.trans_le (le_two_pow_log2Ceil _)
  have term (j : Fin s.key.tupleWords) : GateCube.rowWeight s z ch a t gamma id 7 j.val =
      if id=z ∧ ch=7 ∧ t=0 then gamma.getD j.val 0 else 0 := by
    by_cases component : id=z <;> by_cases channel : ch=7 <;> by_cases slot : t=0 <;>
      simp [GateCube.rowWeight,component,channel,slot,Nat.mod_eq_of_lt (bounded j),Nat.div_eq_of_lt (bounded j),eq_comm]
  simp_rw [term]
  split <;> simp_all

end RCSModel.Soundness.KeccakEndpoints
end
