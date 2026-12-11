module

public import RCSModel.Soundness.KeccakInputTarget

/-! The plain quadratic sumcheck at the end of the exceptional base. Its
candidate polynomial uses the already-bound pack and half challenges, and
only the low instance and wire coordinates are sampled. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakInput

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open RCSModel.Standalone RCSModel.Accumulator TensorSemantics
open scoped ENNReal

def partialSum (n : Nat) (f : List E → E) (pre : List E) : E :=
  Cube.sum (n-pre.length) (fun tail ↦ f (pre++tail))

theorem quadraticFamily {β : Type} (n : Nat) (f : β → List E → E)
    (poly : ∀ q, Cube.QuadraticPresentation (f q)) :
    PlainFamily (fun q ↦ partialSum n (f q)) 2 n := by
  intro q pre pending
  let k := n-(pre.length+1)
  have more : n-pre.length = k+1 := by dsimp [k]; omega
  have rem (r : E) : n-(pre++[r]).length = k := by simp [k]
  constructor
  · refine ⟨(poly q).polynomial k pre,(poly q).degree _ _,fun r ↦ ?_⟩
    simp only [partialSum,rem,(poly q).eval,List.append_assoc,List.cons_append,List.nil_append]
  · simp only [partialSum,more,rem,Cube.sum,List.append_assoc,List.cons_append,List.nil_append]

noncomputable def sumcheckSpecification {β : Type} [Finite β] {C : List Ev → Set β} {L : Nat} {ε : ENNReal}
    (stable : Stable C) (size : ∀ hist, (C hist).ncard ≤ L) (carry : β → Prop) (states : β → States)
    (count m : Nat) (mu weights high : List E) (h v : E)
    (zeros : ∀ q, KeccakStates.ZeroPadding (states q) count) (bound : m ≤ 4)
    (small : m = 4 ∨ high.length = 0 ∧ count ≤ 2^m) (budget : (L:ENNReal)*errE 2 ≤ ε) :
    Spec (sumcheck v 3 (List.replicate (m+11) none))
      (Doomed C (fun q ↦ v = claimSum (states q) high.length (high++[h]) mu weights ∧ carry q))
      (fun res hist ↦ res.1.length = m+11 ∧ Doomed C (fun q ↦
        res.2 = summand m mu weights high h (states q) res.1 ∧ carry q) hist) ε 0 0 := by
  let f := fun q ↦ summand m mu weights high h (states q)
  have family := quadraticFamily (m+11) f fun q ↦
    ((affineLinear m mu weights).product (affineRead m high h (states q))).presentation
  refine (sumcheckSpec (T := 0) stable size carry family (count := 3) (by norm_num) (by norm_num)
    zero_le (by simpa using budget) (m+11) [] v (by simp)).mono ?_ ?_ le_rfl le_rfl le_rfl
  · intro hist doomed
    refine doomed.mono fun q ⟨eq,other⟩ ↦ ⟨?_,other⟩
    simpa only [partialSum,List.length_nil,Nat.sub_zero,List.nil_append,f,
      sum_eq_claimSum m count mu weights high h (states q) (zeros q) bound small] using eq
  · intro res hist good
    refine ⟨good.1,good.2.mono fun q ⟨eq,other⟩ ↦ ⟨?_,other⟩⟩
    simpa only [partialSum,List.nil_append,good.1,Nat.sub_self,Cube.sum,List.append_nil,f] using eq

end RCSModel.Soundness.KeccakInput
end
