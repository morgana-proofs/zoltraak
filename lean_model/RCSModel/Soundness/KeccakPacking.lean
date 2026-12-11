module

public import RCSModel.Soundness.KeccakWeights

/-! The native half-first pack sumcheck. Its honest family is quadratic after
removing the known equality factor, matching the deployed compressed rounds. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakPacking

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Compile
open Finset Polynomial RCSModel.Standalone RCSModel.Soundness.KeccakProduct
open RCSModel.Accumulator.TensorSemantics

def rotate (point : List E) : List E := point.drop 1 ++ point.take 1

noncomputable def g (states : States) (packBits : Nat) (xi : E) (weights point : List E) : E :=
  gt states packBits xi weights (rotate point)

theorem g_degree (states : States) (packBits : Nat) (xi : E) (weights pre post : List E) :
    PolyLE 2 (fun x => g states packBits xi weights (pre++x::post)) := by
  cases pre with
  | nil => simpa only [g,rotate,List.nil_append,List.drop_succ_cons,List.drop_zero,List.take_succ_cons,List.take_zero,List.cons_append,List.nil_append]
      using polyLE_gt states packBits xi weights post []
  | cons head rest =>
    simpa only [g,rotate,List.cons_append,List.drop_succ_cons,List.drop_zero,List.take_succ_cons,List.take_zero,
      List.nil_append,List.append_assoc,List.cons_append] using polyLE_gt states packBits xi weights rest (post++[head])

noncomputable def family (states : States) (packBits : Nat) (xi : E) (weights point bound : List E) : E :=
  ∑ index ∈ range (2^(point.length-bound.length)), eqAt (point.drop bound.length) index *
    g states packBits xi weights (bound++bitsE index (point.length-bound.length))

theorem family_full (states : States) (packBits : Nat) (xi : E) (weights point bound : List E)
    (length : bound.length = point.length) :
    family states packBits xi weights point bound = g states packBits xi weights bound := by
  rw [family,length,Nat.sub_self,List.drop_length]
  simp [bitsE]

/-- Every native pack coordinate has exactly the quadratic degree and the
known equality factor required by `sumcheckRoundPoly 3 value (some eq)`. -/
theorem eqFamily {β : Type} (states : β → States) (packBits : Nat) (xi : E) (weights point : List E) :
    EqFamily (fun candidate bound => family (states candidate) packBits xi weights point bound) point 2 := by
  intro candidate bound shorter
  have remaining : point.length-bound.length = (point.length-(bound.length+1))+1 := by omega
  have drop : point.drop bound.length = point[bound.length] :: point.drop (bound.length+1) :=
    List.drop_eq_getElem_cons shorter
  refine ⟨?_,?_⟩
  · have expression (x : E) : family (states candidate) packBits xi weights point (bound++[x]) =
      ∑ index ∈ range (2^(point.length-(bound.length+1))), eqAt (point.drop (bound.length+1)) index *
        g (states candidate) packBits xi weights (bound++x::bitsE index (point.length-(bound.length+1))) := by
      simp only [family,List.length_append,List.length_singleton,List.append_assoc,List.singleton_append]
    refine PolyLE.congr (f := fun x => ∑ index ∈ range (2^(point.length-(bound.length+1))),
      eqAt (point.drop (bound.length+1)) index *
        g (states candidate) packBits xi weights (bound++x::bitsE index (point.length-(bound.length+1)))) ?_
      (fun x => (expression x).symm)
    exact PolyLE.sum _ fun index _ => PolyLE.const_mul (g_degree ..) _
  · simp only [family,List.length_append,List.length_singleton]
    rw [remaining,sum_cube_succ,drop,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro index _
    rw [eqAt_cons,eqAt_cons,bitsE_two_mul,bitsE_two_mul_add_one]
    have zero_rem : 2*index%2 = 0 := by omega
    have one_rem : (2*index+1)%2 = 1 := by omega
    have zero_quo : 2*index/2 = index := by omega
    have one_quo : (2*index+1)/2 = index := by omega
    simp only [zero_rem,one_rem,zero_quo,one_quo,ite_true,zero_ne_one,ite_false,
      List.append_assoc,List.singleton_append]
    ring

theorem bits_split (low high index : Nat) :
    bitsE index (low+high) = bitsE (index%2^low) low ++ bitsE (index/2^low) high := by
  have divided := booleanPoint_append low high index
  rw [← booleanPoint_mod low index] at divided
  simpa only [booleanPoint_eq_bitsE] using divided

/-- Rotating the half coordinate is an exact permutation of a cube sum. -/
theorem rotation_sum (high : List E) (half : E) (f : List E → E) :
    (∑ index ∈ range (2^(high.length+1)), eqAt (half::high) index * f (rotate (bitsE index (high.length+1)))) =
    ∑ index ∈ range (2^(high.length+1)), eqAt (high++[half]) index * f (bitsE index (high.length+1)) := by
  have donor : (∑ index ∈ range (2^(high.length+1)), eqAt (high++[half]) index * f (bitsE index (high.length+1))) =
      ∑ segment ∈ range 2, eqAt [half] segment * ∑ group ∈ range (2^high.length),
        eqAt high group * f (bitsE group high.length++bitsE segment 1) := by
    simp_rw [bits_split high.length 1]
    exact KeccakStates.half_split high half (fun segment group => f (bitsE group high.length++bitsE segment 1))
  rw [donor,sum_cube_succ]
  simp_rw [bitsE_two_mul,bitsE_two_mul_add_one]
  have rotated (head : E) (tail : List E) : rotate (head::tail) = tail++[head] := by simp [rotate]
  simp_rw [rotated]
  have even (index : Nat) : eqAt (half::high) (2*index) = (1+half)*eqAt high index := by
    rw [eqAt_cons]
    simp [show 2*index%2 = 0 by omega,show 2*index/2 = index by omega]
  have odd (index : Nat) : eqAt (half::high) (2*index+1) = half*eqAt high index := by
    rw [eqAt_cons]
    simp [show (2*index+1)%2 = 1 by omega,show (2*index+1)/2 = index by omega]
  simp_rw [even,odd]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,eqAt_cons,eqAt_nil]
  norm_num only [Nat.zero_mod,Nat.zero_div,Nat.one_mod,ite_false,ite_true,mul_one,bitsE,Nat.reducePow]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro index _
  ring

/-- The product evaluation is exactly the initial claim of the native pack
sumcheck, despite its different coordinate order. -/
theorem family_nil (states : States) (xi : E) (weights high : List E) (half : E) :
    family states high.length xi weights (half::high) [] =
      (Gpoly states high.length (high++[half]) weights).eval xi := by
  have rotated := rotation_sum high half (gt states high.length xi weights)
  have donor := FP_nil states high.length xi weights (high++[half])
  simp only [FP,List.length_nil,Nat.sub_zero,List.drop_zero,List.nil_append] at donor
  simpa only [family,g,List.length_nil,Nat.sub_zero,List.drop_zero,List.nil_append,List.length_cons]
    using rotated.trans donor

open scoped ENNReal

/-- The native pack reduction uses the pinned equality-mode verifier with its
proved real quadratic family. Its point ordering is fully accounted for. -/
noncomputable def specification {β : Type} [Finite β] {C : List Ev → Set β} {L : Nat} {ε : ENNReal}
    (stable : Stable C) (size : ∀ h, (C h).ncard ≤ L) (carry : β → Prop) (states : β → States)
    (xi : E) (weights high : List E) (half value : E) (budget : (L : ENNReal)*errE 3 ≤ ε) :
    Spec (keccakPackRounds (half::high) value)
      (Doomed C (fun candidate => value = (Gpoly (states candidate) high.length (high++[half]) weights).eval xi ∧ carry candidate))
      (fun result h => result.2.length = (half::high).length ∧ Doomed C (fun candidate =>
        result.1 = gt (states candidate) high.length xi weights (rotate result.2) ∧ carry candidate) h) ε 0 0 := by
  refine (packSpec (T := 0) stable size carry (eqFamily states high.length xi weights (half::high))
    le_rfl zero_le (by simpa only [add_zero] using budget) (half::high) [] value rfl).mono ?_ ?_ le_rfl le_rfl le_rfl
  · intro h doomed
    exact doomed.mono fun candidate ⟨correct,kept⟩ => ⟨by rw [family_nil] at correct; exact correct,kept⟩
  · intro result h reduced
    refine ⟨reduced.1,reduced.2.mono fun candidate ⟨correct,kept⟩ => ?_⟩
    constructor
    · rw [List.nil_append,family_full (states candidate) high.length xi weights (half::high) result.2 reduced.1]
      exact correct
    · exact kept

end RCSModel.Soundness.KeccakPacking
end
