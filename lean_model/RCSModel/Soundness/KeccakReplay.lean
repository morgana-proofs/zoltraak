module

public import RCSModel.Soundness.KeccakDeferred

/-! An advice-mode execution replays on the same proof bytes and the same
permutation once its emitted Keccak matrix evaluations have been validated.
The relation preserves the sponge, unread proof suffix, roots and read log.
Its composition rule lets the final accumulator discharge earlier claims. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakReplay

open LeanVM.Parameters LeanVM.Protocol.Compile
open LeanVM.Semantics (KeccakState)
open RCSModel.Standalone RCSModel.Accumulator RCSModel.Accumulator.TensorSemantics

def native (s : RoundState) : RoundState := {s with advice := none}

def Correct (s : RoundState) : Prop :=
  ∀ q ∈ s.obligations, q.value = contraction KeccakMatrix.entries matrixBits q.weight

abbrev Executes {α : Type} (π : KeccakState → KeccakState) (p : VerifierProgram α)
    (t : VerifierProgramState) (a : α) (t' : VerifierProgramState) :=
  run (m := Id) π p t = some (a,t')

private theorem run_seq {α β : Type} (π : KeccakState → KeccakState) (p : VerifierProgram α)
    (k : α → VerifierProgram β) (t : VerifierProgramState) :
    run (m := Id) π (p >>= k) t = (run (m := Id) π p t).bind (fun r ↦ run (m := Id) π (k r.1) r.2) := by
  induction p generalizing t with
  | ret => rfl
  | fail => rfl
  | read f ih => simp only [VerifierProgram.bind_eq,VerifierProgram.bind,run]; split <;> first | exact ih _ _ | rfl
  | sample f ih => exact ih _ _
  | grind bits p ih =>
    simp only [VerifierProgram.bind_eq,VerifierProgram.bind,run]; split
    · dsimp only [Id.instMonad,Bind.bind]; split <;> first | exact ih _ | rfl
    · rfl
  | commit _ _ _ p ih =>
    simp only [VerifierProgram.bind_eq,VerifierProgram.bind,run]; split
    · split <;> first | exact ih _ | rfl
    · rfl
  | query i ps f ih =>
    simp only [VerifierProgram.bind_eq,VerifierProgram.bind,run]; split
    · dsimp only [Id.instMonad,Bind.bind]; split <;> first | exact ih _ _ | rfl
    · rfl

theorem executes_seq {α β : Type} {π : KeccakState → KeccakState} {p : VerifierProgram α}
    {k : α → VerifierProgram β} {t t' : VerifierProgramState} {b : β} :
    Executes π (p >>= k) t b t' ↔ ∃ a t₁, Executes π p t a t₁ ∧ Executes π (k a) t₁ b t' := by
  unfold Executes
  rw [run_seq]
  cases e : run (m := Id) π p t with
  | none => simp
  | some pair =>
    obtain ⟨a,t₁⟩ := pair
    constructor
    · intro h; exact ⟨a,t₁,rfl,h⟩
    · rintro ⟨c,t₂,h,next⟩; cases h; exact next

theorem executes_pure {α : Type} {π : KeccakState → KeccakState} {a b : α}
    {t t' : VerifierProgramState} : Executes π (pure a) t b t' ↔ a=b ∧ t=t' := by
  change some (a,t) = some (b,t') ↔ _
  simp

/-- The return invariant is independent of advice correctness; for example
the visited wire point always has eleven coordinates. -/
def Replays {α : Type} (p : Checks α) (inv : α → Prop := fun _ ↦ True) : Prop :=
  ∀ π s t a s' t', Executes π (p.run s) t (a,s') t' →
    s.obligations ⊆ s'.obligations ∧ inv a ∧
      (Correct s' → Executes π (p.run (native s)) t (a,native s') t')

theorem Replays.pure {α : Type} (a : α) {inv : α → Prop} (ha : inv a) : Replays (pure a) inv := by
  intro π s t b s' t' h
  rcases executes_pure.mp h with ⟨e,rfl⟩
  cases e
  exact ⟨fun _ h ↦ h,ha,fun _ ↦ rfl⟩

theorem Replays.bind {α β : Type} {p : Checks α} {k : α → Checks β} {i : α → Prop} {j : β → Prop}
    (hp : Replays p i) (hk : ∀ a, i a → Replays (k a) j) : Replays (p >>= k) j := by
  intro π s t b s' t' h
  obtain ⟨⟨a,s₁⟩,t₁,h₁,h₂⟩ := executes_seq.mp h
  obtain ⟨sub₁,ha,replay₁⟩ := hp π s t a s₁ t₁ h₁
  obtain ⟨sub₂,hb,replay₂⟩ := hk a ha π s₁ t₁ b s' t' h₂
  exact ⟨fun _ mem ↦ sub₂ (sub₁ mem),hb,fun good ↦ executes_seq.mpr
    ⟨(a,native s₁),t₁,replay₁ (fun q mem ↦ good q (sub₂ mem)),replay₂ good⟩⟩

theorem Replays.lift {α : Type} (p : VerifierProgram α) {inv : α → Prop}
    (hp : ∀ a, VerifierProgramLogic.PossibleReturn p a → inv a) : Replays (liftM p) inv := by
  intro π s t a s' t' h
  obtain ⟨b,t₁,hp₁,hret⟩ := executes_seq.mp h
  rcases executes_pure.mp hret with ⟨e,rfl⟩
  cases e
  exact ⟨fun _ mem ↦ mem,hp a (VerifierProgramLogic.run_success_possible π p t t₁ a hp₁),
    fun _ ↦ executes_seq.mpr ⟨a,t₁,hp₁,rfl⟩⟩

end RCSModel.Soundness.KeccakReplay
end
