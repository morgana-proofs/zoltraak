module

public import RCSModel.Soundness.MatrixContraction

/-! Combined terminal phase of standalone and deferred verification. A false gate contraction
or a false Keccak endpoint forces either rejection or a false returned matrix obligation. -/

@[expose] public section
namespace RCSModel.Soundness.MatrixAction

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.Params
open RCSModel.Standalone RCSModel.Accumulator RCSModel.Soundness.Opening
open scoped ENNReal

def gateDisagrees (s : Standalone.Layout) (words : Nat → UInt64) (g : GateResult) : Prop :=
  g.target ≠ Cube.sum (1+s.key.inputBits+s.key.componentBits) (contractionTerm s words g) ∨
    ∃ i, endpointError s words g.endpoints i ≠ 0

/-- Under the postcondition of the early OOD stage, every surviving gate result must agree
with the same committed witness or give a false deferred matrix claim. The native verifier
checks that claim directly; a recursive child returns it for accumulation. -/
noncomputable def gateOpeningSpec {s : Standalone.Layout} (valid : s.valid = true)
    (W : Word) (g : GateResult) (ood : StackClaim)
    (unique : (answering s.stack s.statement.logInvRate.toNat W ood).Subsingleton)
    (multi : IsMultiaffine s.stack ood.1) :
    Spec (openGateWitness s g ood)
      (fun h ↦ rootShape s.stack s.statement.logInvRate.toNat W h ∧
        ∀ q ∈ answering s.stack s.statement.logInvRate.toNat W ood, gateDisagrees s (candidateWords q) g)
      (fun tensor _ ↦ s.key.freshValue tensor ≠ tensor.value) εmsg 0 0 := by
  classical
  let candidates := answering s.stack s.statement.logInvRate.toNat W ood
  let q : Column s.stack := if h : candidates.Nonempty then h.choose else ⟨Vector.replicate _ 0⟩
  have selected (h : candidates.Nonempty) : q ∈ candidates := by
    simpa only [q,dite_eq_left h] using h.choose_spec
  let words := candidateWords q
  let wrongEnd := ∃ i, endpointError s words g.endpoints i ≠ 0
  let needed := candidates.Nonempty ∧ ¬wrongEnd
  have first := contractSpec s W words g needed
  unfold openGateWitness
  refine (first.mono (fun _ h ↦ ⟨h.1, fun hn ↦ (h.2 q (selected hn.1)).resolve_right hn.2⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' ?_
  rintro ⟨m,r,v⟩
  let falseMatrix := s.key.freshValue m ≠ m.value
  have opened : Spec (openTiled s r v g.endpoints ood)
      (fun h ↦ rootShape s.stack s.statement.logInvRate.toNat W h ∧
        (needed → falseMatrix ∨ v ≠ ordinaryRead s words r))
      (fun _ _ ↦ falseMatrix) εmsg (1/(Fintype.card E : ℝ≥0∞)) 0 := by
    by_cases bad : falseMatrix
    · exact (returnsSpec _).mono (fun _ _ ↦ trivial) (fun _ _ _ ↦ bad) le_rfl zero_le le_rfl
    · refine (openTiledSpec valid W r v g.endpoints ood unique multi).mono ?_
        (fun _ _ h ↦ h.elim) le_rfl le_rfl le_rfl
      rintro _ ⟨root,sc⟩
      refine ⟨root,?_⟩
      intro x hx
      have live : candidates.Nonempty := ⟨x,hx⟩
      have same : x = q := unique hx (selected live)
      rw [same]
      by_cases he : wrongEnd
      · exact Or.inr he
      · exact Or.inl ((sc ⟨live,he⟩).resolve_left bad)
  exact opened.bind' fun _ ↦ Spec.ret (Post := fun tensor _ ↦ s.key.freshValue tensor ≠ tensor.value) m

end RCSModel.Soundness.MatrixAction
end
