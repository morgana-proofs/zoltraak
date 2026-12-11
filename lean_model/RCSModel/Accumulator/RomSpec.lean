module

public import RCSModel.Accumulator.ByteGame
public import LeanVM.Protocol.Keccak.LayerSum
public import LeanVM.Protocol.Compile.SpecRules.Cert

/-! Certificates in the pinned verifier-program calculus. These are fixed-record
certificates; choosing child records adaptively requires a public-root/family
transport in addition to the compiler's fixed-program ROM theorem. -/
@[expose] public section
namespace RCSModel.Accumulator.RomSpec

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.KeccakGkr
open TensorSemantics
open scoped ENNReal

def candidates (_ : List Ev) : Set Unit := Set.univ

theorem candidates_stable : Stable candidates := by intro _ _ _; rfl

theorem candidates_card (history : List Ev) : (candidates history).ncard ≤ 1 := by
  simp [candidates,Set.ncard_univ]

@[simp] theorem candidates_doom (alive : Unit → Prop) (history : List Ev) :
    Doomed candidates alive history ↔ ¬alive () := by
  constructor
  · intro h; exact h () trivial
  · intro h q _; cases q; exact h

def remainingValue (f : List E → E) (n : Nat) (bound : List E) : E :=
  Cube.sum (n-bound.length) (fun tail ↦ f (bound++tail))

theorem remaining_initial (f : List E → E) (n : Nat) : remainingValue f n [] = Cube.sum n f := by
  simp only [remainingValue,List.length_nil,Nat.sub_zero,List.nil_append]

theorem remaining_terminal (f : List E → E) (n : Nat) (bound : List E) (length : bound.length = n) :
    remainingValue f n bound = f bound := by simp only [remainingValue,length,Nat.sub_self,Cube.sum,List.append_nil]

/-- The real jointly weighted sparse T/K summand supplies the pinned compiler
calculus's sumcheck family. No abstract family/degree hypothesis is introduced. -/
theorem plain_family {f : List E → E} (p : Cube.QuadraticPresentation f) (n : Nat) :
    PlainFamily (fun _ : Unit ↦ remainingValue f n) 2 n := by
  intro _ bound length
  let m := n-bound.length-1
  have after : n-(bound++[(0:E)]).length = m := by simp only [List.length_append,List.length_singleton]; omega
  constructor
  · refine ⟨p.polynomial m bound,p.degree m bound,fun r ↦ ?_⟩
    rw [p.eval]
    change Cube.sum (n-(bound++[r]).length) (fun tail ↦ f ((bound++[r])++tail)) = _
    have len : n-(bound++[r]).length = m := by simp only [List.length_append,List.length_singleton]; omega
    rw [len]
    simp only [List.append_assoc,List.singleton_append]
  · change remainingValue f n bound = remainingValue f n (bound++[(0:E)])+
      remainingValue f n (bound++[(1:E)])
    dsimp only [remainingValue]
    have split : n-bound.length = m+1 := by omega
    rw [split,Cube.sum]
    have zero : n-(bound++[(0:E)]).length = m := after
    have one : n-(bound++[(1:E)]).length = m := by simp only [List.length_append,List.length_singleton]; omega
    rw [zero,one]
    simp only [List.append_assoc,List.singleton_append]

/-- Pinned-program sumcheck certificate from a false real cube target to a
false terminal evaluation. Every prover read preserves doom; each challenge's
escape is bounded by two inverse field sizes. -/
noncomputable def sumcheck_spec {f : List E → E} (p : Cube.QuadraticPresentation f)
    (n : Nat) (claim : E) :
    Spec (sumcheck claim 3 (List.replicate n none)) (fun _ ↦ claim ≠ Cube.sum n f)
      (fun result _ ↦ result.1.length = n ∧ result.2 ≠ f result.1) (errE 2) 0 0 := by
  let core := sumcheckSpec (C := candidates) (L₀ := 1) (T := 0) candidates_stable candidates_card
    (fun _ : Unit ↦ True) (plain_family p n) (by decide : 2 ≤ 3) (by decide : 3-1 ≤ 2)
    (zero_le : (0:ENNReal) ≤ errE 2) (by simp) n [] claim (by simp)
  exact core.mono
    (fun _ wrong ↦ by simpa only [candidates_doom,remaining_initial,and_true] using wrong)
    (fun result _ h ↦ ⟨h.1,by
      have wrong : result.2 ≠ remainingValue f n result.1 := by
        simpa only [candidates_doom,List.nil_append,and_true] using h.2
      rwa [remaining_terminal f n result.1 h.1] at wrong⟩)
    le_rfl le_rfl le_rfl

end RCSModel.Accumulator.RomSpec
end
