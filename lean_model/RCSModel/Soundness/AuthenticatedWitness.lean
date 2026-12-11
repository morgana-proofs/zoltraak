module

public import RCSModel.Soundness.CommitmentRoot
public import RCSModel.Soundness.OpeningWeight
public import RCSModel.Accumulator.ProgramTensor
import RCSModel.Accumulator.IdealGame
import LeanVM.Protocol.Verifier.EqKernel

/-! Reconstruct the very bit-table used by tiling from the candidate authenticated by WHIR. -/

@[expose] public section
namespace RCSModel.Soundness.Opening

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.Params
open LeanVM.Protocol.EndToEnd.Front
open RCSModel.Accumulator (eqIndex)
open RCSModel.Accumulator.TensorSemantics RCSModel.Extraction.PermCS
open RCSModel.Soundness.Tiling

def candidateWords {μ : Nat} (q : Column μ) (n : Nat) : UInt64 :=
  (LeanVM.Protocol.EndToEnd.Front.qkAt 0 q n).lane

/-- Dense bit-witness MLE at all six packing coordinates and all logical word coordinates. -/
def denseEvaluation (low pt : List E) (words : Nat → UInt64) : E :=
  ∑ i ∈ Finset.range (2^(pt.length+6)), eqIndex (low++pt) i * bitEmbedding (denseBit words i)

theorem candidate_bit {μ : Nat} (q : Column μ) (word : Nat) (i : Fin 64) :
    bitEmbedding (denseBit (candidateWords q) (i.val+64*word)) =
      KeccakGkr.bitE ((qkAt 0 q word).toBitVec.getLsbD i) := by
  have hi := i.isLt
  have cell : (i.val+64*word)/64 = word := by omega
  have lane : (i.val+64*word)%64 = i.val := by omega
  simp only [denseBit,cell,candidateWords,wordFrame,bitEmbedding_eval,KeccakGkr.bitE,lane,K.lane]
  change (if (if _ then (1 : ZMod 2) else 0) = 0 then (0:E) else 1) = _
  split <;> simp_all [BitVec.getLsb,BitVec.getLsbD]

theorem slice_interpolation {μ : Nat} (q : Column μ) (low pt : List E) (len : low.length = 6) :
    dot (eqKernel low) (List.ofFn (packedSlice q pt)) = denseEvaluation low pt (candidateWords q) := by
  have count : (eqKernel low).length = 64 := by rw [eqKernel_length,len]; rfl
  rw [dot_ofFn _ 64 count, denseEvaluation, sum_packed]
  simp only [packedSlice, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  have small : i.val < 2^low.length := by rw [len]; exact i.isLt
  have weight := aligned_basis low pt i.val k small
  rw [len,show 2^6=64 by decide] at weight
  rw [weight,candidate_bit,eqKernel_getD,ite_eq_left small,eqIndex_eq_eqAt,eqIndex_eq_eqAt]
  ring

/-- If the closing column matches the 64 transmitted slices, the scalar used in the
tiling terminal product is exactly its dense-witness evaluation at the sumcheck point. -/
theorem Closing.authenticated_witness {s r value ends ood} (c : Closing s r value ends ood)
    (q : Column s.stack) (matched : List.ofFn (packedSlice q (c.point.drop 6)) = c.slices) :
    c.witness = denseEvaluation (c.point.take 6) (c.point.drop 6) (candidateWords q) := by
  rw [← c.slice_check,← matched]
  apply slice_interpolation
  simp [c.point_length]

/-- The ring-and-WHIR call in an actual execution trace authenticates the dense evaluation
used in that trace's terminal product, even if the prover chose the 64 slices adaptively. -/
noncomputable def Closing.authenticatedSpec {s r value ends ood} (c : Closing s r value ends ood)
    (valid : s.valid = true) (early : VerifierProgramLogic.PossibleReturn (readOod s.stack) ood)
    (W : Word) :
    let μ := s.stack
    let rate := s.statement.logInvRate.toNat
    Spec (Standalone.ringAndWhir μ rate (c.point.drop 6) c.slices ood)
      (fun h ↦ ShapeOK₀ μ rate (commits h) ∧ wordOf (commits h) 0 = W)
      (fun _ h ↦ ∃ q ∈ Candidates μ rate (thr0Of μ rate) (wordOf (commits h) 0),
        StackClaim.Holds μ ood q ∧
        c.witness = denseEvaluation (c.point.take 6) (c.point.drop 6) (candidateWords q) ∧
        c.result = weight s r c.extra c.point *
          denseEvaluation (c.point.take 6) (c.point.drop 6) (candidateWords q))
      εmsg 0 0 := by
  let sv := fun i : Fin 64 ↦ c.slices.getD i 0
  have sliceList : List.ofFn sv = c.slices := by
    apply List.ext_getElem (by simp [c.slice_count])
    intro i h₁ h₂
    rw [List.getElem_ofFn]
    simp only [sv,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h₂,Option.getD_some]
  have multi : IsMultiaffine s.stack ood.1 := by
    obtain ⟨z,hz,hw⟩ := ood_point early
    rw [hw,← hz]
    exact isMultiaffine_eqEval z
  apply ((ringAndWhirSpec (admissible valid) W _ c.words_fit sv ood multi).congr
    (by rw [sliceList])).mono (fun _ h ↦ h) _ le_rfl le_rfl le_rfl
  rintro _ h ⟨q,hq,matchQ⟩
  have actual := c.authenticated_witness q ((congrArg List.ofFn matchQ.1).trans sliceList)
  exact ⟨q,hq,matchQ.2,actual,by rw [c.product_check,actual]⟩

end RCSModel.Soundness.Opening
end
