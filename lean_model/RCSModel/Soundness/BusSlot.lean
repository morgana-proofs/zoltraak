module

public import RCSModel.Soundness.ChannelOpening
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! Dependence of an honest permutation factor on its final slot bit. This is the coordinate
drawn after the verifier has received both children from each product tree. -/

@[expose] public section
namespace RCSModel.Soundness.BusSlot

open LeanVM.Parameters LeanVM.Protocol.Verifier RCSModel.Standalone RCSModel.Accumulator
open RCSModel.Accumulator.TensorSemantics RCSModel.Soundness.MatrixAction

def LinearOnSlot (f : E → E) : Prop := ∀ x, f x = f 0 + x*(f 1 - f 0)

theorem LinearOnSlot.const (a : E) : LinearOnSlot (fun _ ↦ a) := by intro x; ring
theorem LinearOnSlot.id : LinearOnSlot (fun x ↦ x) := by intro x; ring
theorem LinearOnSlot.add {f g : E → E} (hf : LinearOnSlot f) (hg : LinearOnSlot g) :
    LinearOnSlot (fun x ↦ f x+g x) := by
  intro x
  dsimp only
  rw [hf x,hg x]
  ring
theorem LinearOnSlot.scale {f : E → E} (hf : LinearOnSlot f) (k : E) :
    LinearOnSlot (fun x ↦ k*f x) := by intro x; dsimp only; rw [hf x]; ring

theorem line_sum {α : Type} (xs : List α) (f : α → E → E) (each : ∀ a, LinearOnSlot (f a)) :
    LinearOnSlot (fun x ↦ (xs.map (fun a ↦ f a x)).sum) := by
  induction xs with
  | nil => exact LinearOnSlot.const 0
  | cons a xs ih => simpa only [List.map_cons,List.sum_cons] using (each a).add ih

theorem line_of_coordinates {f : List E → E} (aff : CoordinateAffine f) (tail : List E) :
    LinearOnSlot (fun x ↦ f (x::tail)) := by
  obtain ⟨a,b,affine⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one (aff.degree [] tail)
  have point (x : E) : f (x::tail) = a*x+b := by
    simpa only [affine,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
      List.nil_append] using (aff.eval [] tail x).symm
  intro x
  simp only [point]
  ring

/-- The fold implementing the slot padding polynomial. Once the first bit has been bound,
each remaining step is an affine update of its accumulator at fixed public coordinates. -/
def padStep (n : Nat) (acc : E) (row : E × Nat) : E :=
  let b := eOfNat ((n >>> row.2) % 2)
  (1+b)*row.1+(1+b+row.1)*acc

theorem fold_line (n : Nat) (rows : List (E × Nat)) (acc : E → E) (h : LinearOnSlot acc) :
    LinearOnSlot (fun x ↦ rows.foldl (padStep n) (acc x)) := by
  induction rows generalizing acc with
  | nil => exact h
  | cons row rows ih =>
    exact ih _ ((LinearOnSlot.const _).add (h.scale _))

theorem live_line (tail : List E) (n : Nat) : LinearOnSlot (fun x ↦ liveWeight (x::tail) n) := by
  let b := eOfNat ((n >>> 0) % 2)
  have first : LinearOnSlot (fun x ↦ padStep n 1 (x,0)) := by
    intro x
    dsimp [padStep]
    ring
  have later := fold_line n (tail.zipIdx 1) _ first
  exact (LinearOnSlot.const 1).add (later.scale (1+eOfNat ((n >>> (tail.length+1)) % 2)))

abbrev slotGate := GateResult.withSlot

theorem slot_row (k : Key) (g : GateResult) (tail : List E) (e : Entry) :
    LinearOnSlot (fun x ↦ rowCoefficient k (slotGate g (x::tail)) e) := by
  unfold rowCoefficient slotGate GateResult.withSlot
  split_ifs
  · intro x; dsimp only; ring
  · intro x; dsimp only; ring
  · have line := (line_of_coordinates (CoordinateAffine.kernelAt (e.row/2^(log2Ceil k.tupleWords))) tail).scale
        (e.coefficient * g.operands.gamma.getD (e.row%2^(log2Ceil k.tupleWords)) 0 *
          (eqKernel g.components).getD e.component 0)
    convert line using 1
    funext x
    ring

theorem channel_line (s : Standalone.Layout) (w : Nat → UInt64) (g : GateResult) (tail : List E) (c : Fin 8) :
    LinearOnSlot (fun x ↦ channelValue s w (slotGate g (x::tail)) c) := by
  unfold channelValue
  refine line_sum _ _ fun e ↦ ?_
  by_cases hc : e.channel = c
  · simp only [hc,ite_true]
    have same (x : E) : entryRead s w (slotGate g (x::tail)) e = entryRead s w g e := rfl
    simp only [same,mul_comm _ (entryRead s w g e)]
    exact (slot_row s.key g tail e).scale _
  · simp only [hc,ite_false]
    exact LinearOnSlot.const 0

theorem active_line (s : Standalone.Layout) (tail y z : List E) (right : Bool) :
    LinearOnSlot (fun x ↦ s.activeSlots (x::tail) y z right) := by
  simp only [Standalone.Layout.activeSlots,sumE,← List.sum_eq_foldl]
  exact line_sum _ _ (fun ((c,n),i) ↦ (live_line tail _).scale (eqIndex z i * liveWeight y n.toNat))

end RCSModel.Soundness.BusSlot
end
