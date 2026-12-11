module

public import Statement.Verifier.Transcript

/-! Structural return properties of the pinned verifier instruction language. -/
@[expose] public section
namespace RCSModel.VerifierProgramLogic

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile

/-- A return reachable by some sequence of instruction results. Checks, proof
bytes, and the permutation restrict these results further during execution. -/
inductive PossibleReturn {α : Type} : VerifierProgram α → α → Prop
  | ret (a : α) : PossibleReturn (.ret a) a
  | read {k : E → VerifierProgram α} {a : α} (x : E) :
      PossibleReturn (k x) a → PossibleReturn (.read k) a
  | sample {k : E → VerifierProgram α} {a : α} (x : E) :
      PossibleReturn (k x) a → PossibleReturn (.sample k) a
  | grind {k : VerifierProgram α} {a : α} (bits : Nat) :
      PossibleReturn k a → PossibleReturn (.grind bits k) a
  | commit {k : VerifierProgram α} {a : α} (height width row : Nat) :
      PossibleReturn k a → PossibleReturn (.commit height width row k) a
  | query {k : List (List K) → VerifierProgram α} {a : α}
      (i : Nat) (positions : List Nat) (leaves : List (List K)) :
      PossibleReturn (k leaves) a → PossibleReturn (.query i positions k) a

@[simp] theorem possible_ret_iff {α : Type} (a b : α) :
    PossibleReturn (.ret a) b ↔ a = b := by
  constructor
  · intro h; cases h; rfl
  · intro h; subst b; exact .ret a

@[simp] theorem possible_fail_iff {α : Type} (a : α) :
    PossibleReturn .fail a ↔ False := by
  constructor <;> intro h <;> cases h

@[simp] theorem possible_require_iff (condition : Prop) [Decidable condition] :
    PossibleReturn (VerifierProgram.require condition) () ↔ condition := by
  by_cases h : condition <;> simp [VerifierProgram.require, h]

/-- A returned result of a bind has a corresponding intermediate return. -/
theorem possible_bind_iff {α β : Type} (program : VerifierProgram α)
    (next : α → VerifierProgram β) (b : β) :
    PossibleReturn (program >>= next) b ↔
      ∃ a, PossibleReturn program a ∧ PossibleReturn (next a) b := by
  induction program with
  | ret a => simp [Bind.bind, VerifierProgram.bind]
  | fail => simp [Bind.bind, VerifierProgram.bind]
  | read k ih =>
    constructor
    · intro h
      cases h with
      | read x h => obtain ⟨a,ha,hb⟩ := (ih x).mp h; exact ⟨a,.read x ha,hb⟩
    · rintro ⟨a,ha,hb⟩
      cases ha with
      | read x h => exact .read x ((ih x).mpr ⟨a,h,hb⟩)
  | sample k ih =>
    constructor
    · intro h
      cases h with
      | sample x h => obtain ⟨a,ha,hb⟩ := (ih x).mp h; exact ⟨a,.sample x ha,hb⟩
    · rintro ⟨a,ha,hb⟩
      cases ha with
      | sample x h => exact .sample x ((ih x).mpr ⟨a,h,hb⟩)
  | grind bits k ih =>
    constructor
    · intro h
      cases h with
      | grind _ h => obtain ⟨a,ha,hb⟩ := ih.mp h; exact ⟨a,.grind bits ha,hb⟩
    · rintro ⟨a,ha,hb⟩
      cases ha with
      | grind _ h => exact .grind bits (ih.mpr ⟨a,h,hb⟩)
  | commit height width row k ih =>
    constructor
    · intro h
      cases h with
      | commit _ _ _ h => obtain ⟨a,ha,hb⟩ := ih.mp h; exact ⟨a,.commit height width row ha,hb⟩
    · rintro ⟨a,ha,hb⟩
      cases ha with
      | commit _ _ _ h => exact .commit height width row (ih.mpr ⟨a,h,hb⟩)
  | query i positions k ih =>
    constructor
    · intro h
      cases h with
      | query _ _ leaves h => obtain ⟨a,ha,hb⟩ := (ih leaves).mp h; exact ⟨a,.query i positions leaves ha,hb⟩
    · rintro ⟨a,ha,hb⟩
      cases ha with
      | query _ _ leaves h => exact .query i positions leaves ((ih leaves).mpr ⟨a,h,hb⟩)

/-- A successful byte-level interpretation follows one of the program's return
paths. The permutation can be any fixed interpretation of the shared oracle. -/
theorem run_success_possible {α : Type} (π : KeccakState → KeccakState)
    (program : VerifierProgram α) (initial final : VerifierProgramState) (a : α)
    (success : run (m := Id) π program initial = some (a, final)) :
    PossibleReturn program a := by
  induction program generalizing initial final with
  | ret value => simp only [run] at success; cases success; exact .ret a
  | fail => simp [run] at success
  | read k ih =>
    simp only [run] at success
    split at success
    · exact .read _ (ih _ _ _ success)
    · contradiction
  | sample k ih =>
    simp only [run] at success
    exact .sample _ (ih _ _ _ success)
  | grind bits k ih =>
    simp only [run] at success
    split at success
    · dsimp only [Bind.bind, Id.instMonad] at success
      split at success
      · exact .grind bits (ih _ _ success)
      · contradiction
    · contradiction
  | commit height width row k ih =>
    simp only [run] at success
    split at success
    · dsimp only [Bind.bind, Id.instMonad] at success
      split at success
      · exact .commit height width row (ih _ _ success)
      · contradiction
    · contradiction
  | query i positions k ih =>
    simp only [run] at success
    split at success
    · dsimp only [Bind.bind, Id.instMonad] at success
      split at success
      · exact .query i positions _ (ih _ _ _ success)
      · contradiction
    · contradiction

end RCSModel.VerifierProgramLogic
end
