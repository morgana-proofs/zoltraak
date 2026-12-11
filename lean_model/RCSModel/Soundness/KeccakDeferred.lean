module

public import RCSModel.Soundness.KeccakSharedFamilies
public import RCSModel.Accumulator.Concrete

/-! The deferred Keccak matrix obligation is the exact linear projection used
by the native χ terminal; it has no iota term and no witness-dependent map. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakDeferred

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open RCSModel.Standalone RCSModel.Accumulator RCSModel.Accumulator.TensorSemantics
open Finset

private theorem dot_comm (left right : List E) : dot left right = dot right left := by
  unfold dot
  rw [List.zipWith_comm_of_comm mul_comm]

set_option maxHeartbeats 200000 in
theorem output_cube (claim : RoundClaim) (width : claim.output.length = 11)
    (wire : Nat) (inside : wire < 1600) :
    claim.outputWeight (booleanPoint 11 wire) = (KeccakWeights.raw claim.output claim.beta).getD wire 0 := by
  have split : booleanPoint 11 wire = booleanPoint 6 wire ++ booleanPoint 5 (wire/64) :=
    booleanPoint_append 6 5 wire
  have take : (booleanPoint 11 wire).take 6 = booleanPoint 6 wire := by
    rw [split]; simp [booleanPoint_length]
  have drop : (booleanPoint 11 wire).drop 6 = booleanPoint 5 (wire/64) := by
    rw [split]; simp [booleanPoint_length]
  have low : (claim.output.take 6).length = 6 := by simp [width]
  have high : wire/64 < 25 := by omega
  let values := (List.range 25).map fun lane =>
    let lanes := eqKernel (claim.output.drop 6)
    lanes.getD lane 0 + claim.beta *
      (lanes.getD (keccakAlong (64*lane) 4/64) 0 +
        claim.beta * lanes.getD (keccakAlong (64*lane) 3/64) 0)
  have len : values.length = 25 := by simp [values]
  have selected : dot values ((eqKernel (booleanPoint 5 (wire/64))).take 25) =
      KeccakWeights.laneWeight claim.output claim.beta (wire/64) := by
    rw [dot_comm,show 25 = values.length from len.symm,dot_eqKernel]
    · simp only [len,booleanPoint_eq_bitsE]
      have basis (i : Nat) (bound : i ∈ range 25) :
          eqAt (bitsE (wire/64) 5) i = if i = wire/64 then 1 else 0 :=
        eqAt_bitsE_lt (by omega) (by have := mem_range.mp bound; omega)
      rw [Finset.sum_congr rfl (fun i hi => congrArg (· * values.getD i 0) (basis i hi))]
      simp only [ite_mul,one_mul,zero_mul]
      rw [Finset.sum_ite_eq']
      simp [high,values,List.getD_eq_getElem?_getD,KeccakWeights.laneWeight]
    · simp [len,booleanPoint_length]
  rw [RoundClaim.outputWeight,take,drop]
  change eqEval (claim.output.take 6) (booleanPoint 6 wire) *
    dot values ((eqKernel (booleanPoint 5 (wire/64))).take 25) = _
  have lowEval : eqEval (claim.output.take 6) (booleanPoint 6 wire) = eqAt (claim.output.take 6) wire := by
    simpa only [low] using (eqEval_booleanPoint (claim.output.take 6) wire).trans
      (KeccakMatrix.basis_eq (claim.output.take 6) wire)
  rw [selected,lowEval,KeccakWeights.raw_getD claim.output claim.beta width wire inside]
  have mod : eqAt (claim.output.take 6) wire = eqAt (claim.output.take 6) (wire%64) := by
    simpa only [low,show (2:Nat)^6 = 64 by decide] using eqAt_mod (claim.output.take 6) wire
  rw [mod]
  exact mul_comm _ _

theorem weight_cube (claim : RoundClaim) (outputWidth : claim.output.length = 11)
    (inputWidth : claim.input.length = 11) (row column : Nat) (inside : row < 1600) :
    claim.weight (booleanPoint 22 (row+2048*column)) =
      (KeccakWeights.raw claim.output claim.beta).getD row 0 * eqAt claim.input column := by
  have low : (row+2048*column)%2048 = row := by omega
  have high : (row+2048*column)/2048 = column := by omega
  have prefixPoint : booleanPoint 11 (row+2048*column) = booleanPoint 11 row := by
    rw [← booleanPoint_mod 11 (row+2048*column)]
    simp only [show 2^11 = 2048 from rfl,low]
  have split : booleanPoint 22 (row+2048*column) = booleanPoint 11 row ++ booleanPoint 11 column := by
    rw [booleanPoint_append 11 11,prefixPoint]
    simp only [show 2^11 = 2048 from rfl,high]
  rw [RoundClaim.weight,show wireBits = 11 from rfl,split]
  simp only [List.take_append,List.drop_append,booleanPoint_length,Nat.sub_self,
    List.take_zero,List.drop_zero,List.append_nil]
  rw [List.take_of_length_le (by simp [booleanPoint_length]),List.drop_eq_nil_of_le (by simp [booleanPoint_length]),List.nil_append]
  rw [output_cube claim outputWidth row inside,← inputWidth,eqEval_booleanPoint,KeccakMatrix.basis_eq]

/-- The actual deferred matrix functional is exactly the projected value in
the native χ terminal, at every pair of eleven-coordinate points. -/
theorem contraction_projection (claim : RoundClaim) (outputWidth : claim.output.length = 11)
    (inputWidth : claim.input.length = 11) :
    contraction KeccakMatrix.entries matrixBits claim.weight =
      dot (keccakLinearTranspose (KeccakWeights.raw claim.output claim.beta))
        ((eqKernel claim.input).take 1600) := by
  rw [Whir.Complete.dot_eq_sum]
  · rw [keccakLinearTranspose_length,← Fin.sum_univ_eq_sum_range]
    simp only [contraction,KeccakMatrix.entries,Whir.Complete.sumE_eq,List.map_flatten,List.sum_flatten,
      List.map_map,List.map_ofFn,List.sum_ofFn,Function.comp_def,one_mul]
    apply Finset.sum_congr rfl
    intro column _
    have inside := column.isLt
    rw [KeccakMatrix.transpose_column _ _ inside,KeccakMatrix.kernel_at _ inputWidth _ inside]
    have same : ((KeccakMatrix.images column).map fun row =>
        claim.weight (booleanPoint matrixBits (row+2048*column.val))).sum =
        ((KeccakMatrix.images column).map fun row =>
          (KeccakWeights.raw claim.output claim.beta).getD row 0 * eqAt claim.input column).sum := by
      apply congrArg (List.sum : List E → E)
      apply List.map_congr_left
      intro row member
      exact weight_cube claim outputWidth inputWidth row column
        (KeccakMatrix.images_lt column inside row member)
    rw [same,KeccakMatrix.images_sum,KeccakMatrix.columnSum]
    simp only [add_mul,Finset.sum_mul]
  · rw [keccakLinearTranspose_length,List.length_take,eqKernel_length,inputWidth]
    decide

theorem contraction_native (claim : ChiClaim) (beta : E) (chosen : claim.beta = some beta)
    (outputWidth : claim.output.length = 11) (input : List E) (inputWidth : input.length = 11)
    (value : E) :
    contraction KeccakMatrix.entries matrixBits (RoundClaim.weight ⟨claim.output,beta,input,value⟩) =
      dot claim.weights ((eqKernel input).take 1600) := by
  rw [contraction_projection _ outputWidth inputWidth,
    KeccakWeights.raw_eq_batchW _ _ outputWidth,KeccakWeights.weights_beta claim beta chosen outputWidth]

/-- The advice head is a scalar of the fixed matrix functional. No advice is
used for an identity projection; missing advice is permitted only on the
native-computation path, while an exhausted explicit list is rejected. -/
def AdviceValid (claim : ChiClaim) (input : List E) (state : RoundState) : Prop :=
  match claim.beta,state.advice with
  | some beta,some (value::_) =>
    value = contraction KeccakMatrix.entries matrixBits (RoundClaim.weight ⟨claim.output,beta,input,value⟩)
  | some _,some [] => False
  | _,_ => True

theorem project_valid (claim : ChiClaim) (outputWidth : claim.output.length = 11)
    (input : List E) (inputWidth : input.length = 11) (state : RoundState)
    (valid : AdviceValid claim input state) :
    (claim.project claim.weights input).run state =
      LeanVM.Protocol.Compile.VerifierProgram.ret (dot claim.weights ((eqKernel input).take 1600),
        KeccakProjection.record claim input (dot claim.weights ((eqKernel input).take 1600)) state) := by
  cases beta : claim.beta with
  | none => simp [ChiClaim.project,beta,KeccakProjection.record,StateT.run_pure]
  | some b =>
    cases advice : state.advice with
    | none => exact KeccakProjection.project_computed claim claim.weights input state advice
    | some values =>
      cases values with
      | nil => simp [AdviceValid,beta,advice] at valid
      | cons value tail =>
        have scalar : value = dot claim.weights ((eqKernel input).take 1600) := by
          exact (show value = contraction KeccakMatrix.entries matrixBits
            (RoundClaim.weight ⟨claim.output,b,input,value⟩) from by simpa only [AdviceValid,beta,advice] using valid).trans
              (contraction_native claim b beta outputWidth input inputWidth value)
        simp [ChiClaim.project,beta,advice,KeccakProjection.record,StateT.run_bind,StateT.run_get,
          StateT.run_set,StateT.run_map,LeanVM.Protocol.Compile.VerifierProgram.bind,
          LeanVM.Protocol.Compile.VerifierProgram.pure_eq,scalar]
        rfl

/-- A returned projection records its scalar even if that scalar was supplied
as advice. Consequently the recursive verifier can discharge its correctness
from the accumulated child obligations after all the transcript queries. -/
theorem project_return (claim : ChiClaim) (outputWidth : claim.output.length = 11)
    (input : List E) (inputWidth : input.length = 11) (state result : RoundState) (value : E)
    (returned : VerifierProgramLogic.PossibleReturn ((claim.project claim.weights input).run state) (value,result)) :
    result = KeccakProjection.record claim input value state ∧
      ((∀ q ∈ result.obligations, q.value = contraction KeccakMatrix.entries matrixBits q.weight) →
        value = dot claim.weights ((eqKernel input).take 1600)) := by
  by_cases valid : AdviceValid claim input state
  · rw [project_valid claim outputWidth input inputWidth state valid] at returned
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((VerifierProgramLogic.possible_ret_iff _ _).mp returned)
    exact ⟨rfl,fun _ ↦ rfl⟩
  cases hβ : claim.beta with
  | none => simp [AdviceValid,hβ] at valid
  | some beta =>
    cases ha : state.advice with
    | none => simp [AdviceValid,hβ,ha] at valid
    | some values =>
      cases values with
      | nil =>
        simp [ChiClaim.project,hβ,ha,StateT.run_bind,StateT.run_get,StateT.run_set,
          StateT.run_map,LeanVM.Protocol.Compile.VerifierProgram.bind,
          LeanVM.Protocol.Compile.VerifierProgram.pure_eq] at returned
      | cons head tail =>
        have actual : (claim.project claim.weights input).run state =
            LeanVM.Protocol.Compile.VerifierProgram.ret (head,KeccakProjection.record claim input head state) := by
          simp [ChiClaim.project,hβ,ha,KeccakProjection.record,StateT.run_bind,StateT.run_get,
            StateT.run_set,StateT.run_map,LeanVM.Protocol.Compile.VerifierProgram.bind,
            LeanVM.Protocol.Compile.VerifierProgram.pure_eq]
          rfl
        rw [actual] at returned
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj ((VerifierProgramLogic.possible_ret_iff _ _).mp returned)
        refine ⟨rfl,fun agreed ↦ ?_⟩
        let q : RoundClaim := ⟨claim.output,beta,input,head⟩
        have member : q ∈ (KeccakProjection.record claim input head state).obligations := by
          simp [KeccakProjection.record,hβ,q]
        exact (agreed q member).trans (contraction_native claim beta hβ outputWidth input inputWidth head)

end RCSModel.Soundness.KeccakDeferred
end
