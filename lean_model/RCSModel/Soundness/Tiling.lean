module

public import RCSModel.Standalone.Layout
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Ring

/-! A tile's equality tests are the sum over all matched Boolean addresses on its
free instance and column axes. The verifier evaluates the two products in closed form. -/

@[expose] public section

namespace RCSModel.Soundness.Tiling

open LeanVM.Parameters LeanVM.Protocol.Verifier
open RCSModel.Standalone

/-- Dense evaluation on the Boolean cube. At each free bit the two axes both
take zero, or both take one. -/
def matchedSum : List E → List E → E
  | x :: xs, y :: ys =>
    let rest := matchedSum xs ys
    (1+x)*(1+y)*rest + x*y*rest
  | _, _ => 1

theorem matchedSum_eq (xs ys : List E) : matchedSum xs ys = eqEval xs ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [matchedSum, ih, eqEval, ← List.prod_eq_foldl, List.zipWith_cons_cons, List.prod_cons]
      have h : (2 : E) = 0 := CharP.cast_eq_zero E 2
      linear_combination (norm := ring) x*y*(List.zipWith (fun x z : E ↦ 1+x+z) xs ys).prod * h

def fixedWeight (t : Tile) (s : Standalone.Layout) (p : LocalPoint) (source : List E) : E :=
  let a := t.localBits.toNat
  let b := t.instanceBits.toNat
  let c := t.component.toNat
  let n := (s.statement.counts.getD c 0).toNat
  Accumulator.eqIndex p.z c * suffix p.a a t.localOffset.toNat *
    suffix p.y b ((n >>> (b+1)) <<< (b+1)) * suffix source (a+b) t.sourceOffset.toNat

/-- The matching-variable sum can be evaluated independently on the two axes. -/
theorem tile_weight (t : Tile) (s : Standalone.Layout) (p : LocalPoint) (src : List E) :
    t.weight s p src = fixedWeight t s p src *
      matchedSum (p.y.take t.instanceBits.toNat) (src.take t.instanceBits.toNat) *
      matchedSum (p.a.take t.localBits.toNat) ((src.drop t.instanceBits.toNat).take t.localBits.toNat) := by
  simp only [matchedSum_eq]
  rfl

end RCSModel.Soundness.Tiling
