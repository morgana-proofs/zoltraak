module

public import RCSModel.Accumulator.ProgramLogic
public import RCSModel.Soundness.Support
public import LeanVM.Protocol.Compile.Spec

/-! Structural return facts can accompany an adaptive certificate without
being added to its cryptographic or semantic assumptions. -/
@[expose] public section
namespace RCSModel.Soundness.ProgramSpec

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile RCSModel.VerifierProgramLogic

theorem possible_after_ret {α : Type} (p : VerifierProgram α) (events : List Ev) (a : α)
    (seen : p.after events = some (.ret a)) : PossibleReturn p a := by
  induction events generalizing p with
  | nil =>
    rw [VerifierProgram.after] at seen
    obtain rfl := Option.some.inj seen
    exact .ret a
  | cons e es ih =>
    cases p <;> cases e <;> simp only [VerifierProgram.after,reduceCtorEq] at seen
    all_goals try (split at seen <;> try contradiction)
    all_goals first
      | exact .read _ (ih _ seen)
      | exact .sample _ (ih _ seen)
      | exact .grind _ (ih _ seen)
      | exact .commit _ _ _ (ih _ seen)
      | exact .query _ _ _ (ih _ seen)

def withPossible {α : Type} {p : VerifierProgram α} {Pre : List Ev → Prop}
    {Post : α → List Ev → Prop} {ε L T : ENNReal} (spec : Spec p Pre Post ε L T) :
    Spec p Pre (fun a h => PossibleReturn p a ∧ Post a h) ε L T :=
  {spec with post := fun reach seen doom =>
    ⟨possible_after_ret p _ _ seen,spec.post reach seen doom⟩}

end RCSModel.Soundness.ProgramSpec
end
