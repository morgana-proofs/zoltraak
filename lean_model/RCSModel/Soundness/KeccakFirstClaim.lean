module

public import RCSModel.Soundness.KeccakOutputTable

/-! The initial χ claim of the standalone verifier. The instance coordinates
may have fewer than four bits; the unused low-pack weights are then zero. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakOutput

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr RCSModel.Standalone
open RCSModel.Accumulator TensorSemantics Finset

def lowWeights (inst : List E) : List E :=
  let m := eqKernel (inst.take 4)
  m ++ List.replicate (16-m.length) 0

def nativeFirst (v : E) (inst wire : List E) (h : E) : ChiClaim :=
  ⟨v,lowWeights inst,h::inst.drop 4,wire,none⟩

private theorem pad_get (xs : List E) (extra i : Nat) :
    (xs++List.replicate extra 0).getD i 0 = xs.getD i 0 := by
  induction xs generalizing i with
  | nil => simp [List.getD_eq_getElem?_getD,List.getElem?_replicate]; split <;> simp
  | cons a rest ih =>
    cases i with
    | zero => rfl
    | succ j => simpa only [List.cons_append,List.getD_cons_succ] using ih j

theorem firstWeights (v : E) (inst wire : List E) (h : E) (width : wire.length = 11)
    (a : Nat) (ha : a < 1600) :
    (nativeFirst v inst wire h).weights.getD a 0 = eqAt wire a := by
  have raw : (nativeFirst v inst wire h).weights = KeccakWeights.raw wire 0 := by
    simp [nativeFirst,ChiClaim.weights,KeccakWeights.raw,KeccakWeights.laneWeight]
  have high : (wire.drop 6).length = 5 := by simp [width]
  have lane : a/64 < 2^5 := by omega
  have laneWeight : KeccakWeights.laneWeight wire 0 (a/64) = eqAt (wire.drop 6) (a/64) := by
    simp only [KeccakWeights.laneWeight,zero_mul,add_zero,List.getD_toArray,eqKernel_getD,
      high,ite_eq_left lane]
  rw [raw,KeccakWeights.raw_getD _ _ width _ ha,KeccakWeights.eqAt_split wire a width,laneWeight,mul_comm]

private theorem pack_sum (inst : List E) (f : Nat → E) :
    (∑ g ∈ range (2^(inst.drop 4).length), eqAt (inst.drop 4) g *
      ∑ i ∈ range 16, (lowWeights inst).getD i 0 * f (i+16*g)) =
      ∑ y ∈ range (2^inst.length), eqAt inst y * f y := by
  let low := inst.take 4
  let high := inst.drop 4
  have split : low++high = inst := List.take_append_drop 4 inst
  have lw : low.length ≤ 4 := by simp [low]
  have bound : 2^low.length ≤ 16 := Nat.pow_le_pow_right (by decide : 0 < 2) lw
  have len : 2^inst.length = 2^high.length * 2^low.length := by
    rw [← split,List.length_append,pow_add,Nat.mul_comm]
  rw [len,Finset.sum_range_mul]
  apply Finset.sum_congr rfl
  intro g hg
  have gBound : g < 2^high.length := mem_range.mp hg
  have scale : 16*g = 2^low.length*g := by
    by_cases enough : 4 ≤ inst.length
    · simp [low,enough]
    · have zero : high.length = 0 := by simp [high]; omega
      have : g = 0 := by simp [zero] at gBound; omega
      simp [this]
  rw [Finset.mul_sum]
  let term := fun i ↦ eqAt high g * ((lowWeights inst).getD i 0 * f (i+16*g))
  change (∑ i ∈ range 16,term i) = _
  have cut : ∑ i ∈ range (2^low.length), term i = ∑ i ∈ range 16,term i :=
    Finset.sum_subset (Finset.range_mono bound) fun i _ outside ↦ by
      simp only [term,lowWeights,pad_get,eqKernel_getD]
      rw [ite_eq_right (by simpa [low,mem_range] using outside)]
      ring
  rw [← cut]
  apply Finset.sum_congr rfl
  intro i hi
  have il : i < 2^low.length := mem_range.mp hi
  have eq := aligned_basis low high i g il
  simp only [eqIndex_eq_eqAt,split] at eq
  have il' : i < 2^(inst.take 4).length := il
  simp only [term,lowWeights,pad_get,eqKernel_getD,ite_eq_left il',scale,
    Nat.add_comm (2^low.length*g) i,eq]
  ring

theorem instance_weights (inst : List E) (h : E) (f : Nat → Nat → E) :
    (∑ z ∈ range (2^((inst.drop 4).length+1)), eqAt (inst.drop 4 ++ [h]) z *
      ∑ i ∈ range 16, (lowWeights inst).getD i 0 *
        f (z/2^(inst.drop 4).length) (i+16*(z%2^(inst.drop 4).length))) =
      ∑ t ∈ range 2, eqAt [h] t * ∑ y ∈ range (2^inst.length), eqAt inst y * f t y := by
  rw [KeccakStates.half_split (inst.drop 4) h
    (fun t g ↦ ∑ i ∈ range 16, (lowWeights inst).getD i 0 * f t (i+16*g))]
  apply Finset.sum_congr rfl
  intro t _
  rw [pack_sum]

private theorem sum_wires (wire : List E) (width : wire.length = 11) (f : Nat → E) :
    (∑ a ∈ range (2^wire.length), eqIndex wire a * (if a < 1600 then f a else 0)) =
      ∑ a ∈ range 1600, eqAt wire a * f a := by
  let term := fun a ↦ eqIndex wire a * (if a < 1600 then f a else 0)
  change (∑ a ∈ range _,term a) = _
  have cut : ∑ a ∈ range 1600,term a = ∑ a ∈ range (2^wire.length),term a :=
    Finset.sum_subset (Finset.range_mono (by rw [width]; decide)) fun a _ outside ↦ by
      simp [term,Finset.mem_range.mpr.mt outside]
  rw [← cut]
  exact Finset.sum_congr rfl fun a hi ↦ by simp [term,Finset.mem_range.mp hi,eqIndex_eq_eqAt]

theorem first_sum (states : States) (v : E) (inst wire : List E) (h : E) (width : wire.length = 11) :
    claimSum states (inst.drop 4).length (KeccakPacking.rotate (nativeFirst v inst wire h).pack)
      (nativeFirst v inst wire h).mu (nativeFirst v inst wire h).weights =
      evaluateAxes inst wire h (fun y t a ↦ if a < 1600 then bitE (states t y a) else 0) := by
  let G := fun t y ↦ ∑ a ∈ range 1600, eqAt wire a * bitE (states t y a)
  have wireSum (t y : Nat) :
      (∑ a ∈ range 1600, (nativeFirst v inst wire h).weights.getD a 0 * bitE (states t y a)) = G t y :=
    Finset.sum_congr rfl fun a hi ↦ congrArg (· * bitE (states t y a)) (firstWeights v inst wire h width a (mem_range.mp hi))
  change (∑ z ∈ range (2^((inst.drop 4).length+1)), eqAt (inst.drop 4++[h]) z *
    ∑ i ∈ range 16, (lowWeights inst).getD i 0 * ∑ a ∈ range 1600,
      (nativeFirst v inst wire h).weights.getD a 0 * bitE (states (z/2^(inst.drop 4).length)
        (i+16*(z%2^(inst.drop 4).length)) a)) = _
  simp_rw [wireSum]
  rw [instance_weights]
  have distribute (y a : Nat) : eqIndex wire a *
      ((1+h)*(if a < 1600 then bitE (states 0 y a) else 0) +
        h*(if a < 1600 then bitE (states 1 y a) else 0)) =
      (1+h)*(eqIndex wire a*(if a < 1600 then bitE (states 0 y a) else 0)) +
        h*(eqIndex wire a*(if a < 1600 then bitE (states 1 y a) else 0)) := by ring
  have combine (y : Nat) : (∑ a ∈ range (2^wire.length), eqIndex wire a *
      ((1+h)*(if a < 1600 then bitE (states 0 y a) else 0)+
        h*(if a < 1600 then bitE (states 1 y a) else 0))) = (1+h)*G 0 y + h*G 1 y := by
    simp_rw [distribute,Finset.sum_add_distrib]
    rw [← Finset.mul_sum,← Finset.mul_sum,sum_wires wire width,sum_wires wire width]
  unfold evaluateAxes
  simp only [combine,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  have z : eqAt [h] 0 = 1+h := by simp [eqAt_cons]
  have o : eqAt [h] 1 = h := by simp [eqAt_cons]
  rw [z,o,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [eqIndex_eq_eqAt]; ring

end RCSModel.Soundness.KeccakOutput
end
