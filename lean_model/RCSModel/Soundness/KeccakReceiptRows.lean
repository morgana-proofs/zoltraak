module

public import RCSModel.Soundness.KeccakFrame
public import RCSModel.Extraction.RowWeights

/-! Action of the implicit Keccak receive matrix. Each group of 64 entries
reconstructs one lane at the actual committed input or output offset. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakEndpoints

open LeanVM.Parameters LeanVM.Protocol.Verifier RCSModel.Standalone RCSModel.R1CSKeccakPermCS
open RCSModel.Extraction.PermCS NativeAgreement RCSModel.Soundness.Tiling Finset

private theorem listSum (n : Nat) (f : Nat → E) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem lane_projection (s : Standalone.Layout) (w : Nat → UInt64) (id y block : Nat) (j : Fin 25) :
    word_to_F128 ((state s w id y block)[j.val]) =
      ∑ b : Fin 64, eOfNat (2^b.val) * bitEmbedding (localBit s w y id (2048*block+(64*j.val+b.val))) := by
  unfold state
  rw [Vector.getElem_ofFn,packedBits_projection]
  apply sum_congr rfl
  intro b _
  by_cases z : localBit s w y id (2048*block+(64*j.val+b.val)) = 0 <;>
    simp [bitEmbedding_eval,z,basis,eOfNat,word_to_F128,word_to_F64,F64_to_F128,K.ofBits,K.ofLane,UInt64.toBitVec_ofNat']

private theorem block_rows (s : Standalone.Layout) (w : Nat → UInt64) (id y start block : Nat)
    (weight : Nat → Nat → Nat → E) (read : Nat → Nat → E)
    (agrees : ∀ i < 1600, read id (2048*block+i) = bitEmbedding (localBit s w y id (2048*block+i))) :
    (((List.range 1600).map (fun i ↦ (⟨7,start+i/64,some (2048*block+i),id,eOfNat (2^(i%64))⟩ : Standalone.Entry))).map
      (weighted weight read)).sum =
      ∑ j : Fin 25, weight id 7 (start+j.val) * word_to_F128 ((state s w id y block)[j.val]) := by
  simp only [List.map_map]
  rw [listSum,show 1600 = 25*64 by decide,Finset.sum_range_mul,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro lane _
  rw [← Fin.sum_univ_eq_sum_range,lane_projection,Finset.mul_sum]
  apply sum_congr rfl
  intro b _
  have hb := b.isLt
  have hj := lane.isLt
  have hi : 64*lane.val+b.val < 1600 := by omega
  simp only [Function.comp_apply,weighted,sparseValue,Option.elim_some,
    show (64*lane.val+b.val)/64 = lane.val by omega,
    show (64*lane.val+b.val)%64 = b.val by omega,agrees _ hi]
  rfl

def receiptWeight (s : Standalone.Layout) (w : Nat → UInt64) (id y : Nat) (weight : Nat → E) : E :=
  weight 1 * word_to_F128 id.toUInt64 +
    (∑ j : Fin 25, weight (2+j.val) * word_to_F128 ((state s w id y 1)[j.val])) +
    ∑ j : Fin 25, weight (27+j.val) * word_to_F128 ((state s w id y 2)[j.val])

theorem implicit_rows (s : Standalone.Layout) (w : Nat → UInt64) (id y : Nat)
    (weight : Nat → Nat → Nat → E) (read : Nat → Nat → E)
    (agrees : ∀ block ∈ [1,2], ∀ i < 1600, read id (2048*block+i) =
      bitEmbedding (localBit s w y id (2048*block+i))) :
    ((keccakEntries id).map (weighted weight read)).sum = receiptWeight s w id y (weight id 7) := by
  have A := block_rows s w id y 2 1 weight read (agrees 1 (by simp))
  have B := block_rows s w id y 27 2 weight read (agrees 2 (by simp))
  simp only [keccakEntries,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,List.sum_append]
  rw [show 2048 = 2048*1 by decide, A,show 4096 = 2048*2 by decide,B]
  unfold receiptWeight
  by_cases e : id=0
  · simp [e,show word_to_F128 (0:UInt64) = 0 from rfl]
  · simp [e,weighted,sparseValue,add_assoc,show eOfNat id = word_to_F128 id.toUInt64 from rfl]

end RCSModel.Soundness.KeccakEndpoints
end
