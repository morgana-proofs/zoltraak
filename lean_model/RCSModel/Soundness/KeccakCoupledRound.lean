module

public import RCSModel.Soundness.KeccakCoupledSlots

/-! Specialization of the shared certificate to an active Keccak term and to
an ordinary flush. Each reads a scalar before drawing its challenge. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakCoupled

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open RCSModel.Standalone RCSModel.VerifierProgramLogic SharedChallenge SharedStep SharedMessages
open scoped ENNReal

def Starts {α : Type} (p : VerifierProgram α) : Prop := ∃ k, p = .read k

theorem starts_bind {α γ : Type} {p : VerifierProgram α} (active : Starts p) (next : α → VerifierProgram γ) :
    Starts (p >>= next) := by rcases active with ⟨k,rfl⟩; exact ⟨_,rfl⟩

theorem messages_start {α : Type} (xs : List (Bool × E)) (next : List (List E) → VerifierProgram α)
    (active : xs.any Prod.fst = true ∨ ∀ l, Starts (next l)) : Starts (messages xs >>= next) := by
  induction xs generalizing next with
  | nil => simpa [messages] using (active.resolve_left (by simp)) []
  | cons e rest ih =>
    rcases e with ⟨flag,v⟩
    cases flag with
    | false =>
      simp only [messages,List.mapM_cons,Bool.false_eq_true,ite_false,pure_bind,bind_assoc] 
      change Starts (messages rest >>= fun tail ↦ next ([]::tail))
      apply ih
      rcases active with h | h
      · exact Or.inl (by simpa using h)
      · exact Or.inr (fun tail ↦ h ([]::tail))
    | true =>
      simp only [messages,List.mapM_cons,ite_true,bind_assoc]
      exact ⟨_,rfl⟩

theorem phase_start (st : RoundState) (χ : Option (E × Option E))
    (live : (pairs st).any Prod.fst = true ∨ χ.isSome = true) : Starts (readPhase st χ) := by
  unfold readPhase
  apply messages_start
  rcases live with ord | chi
  · exact Or.inl ord
  · refine Or.inr (fun _ ↦ starts_bind ?_ _)
    cases χ with
    | none => cases chi
    | some pair => rcases pair with ⟨v,mode⟩; cases mode <;> exact ⟨_,rfl⟩

theorem parserLead_zero {α : Type} (p : VerifierProgram α) (t : ENNReal) (first : Starts p) :
    parserLead p t = 0 := by obtain ⟨k,rfl⟩ := first; rfl

theorem update_advice (st : RoundState) (msgs : List (List E)) (r : E) :
    (update st msgs r).advice = st.advice := by
  simp only [update]; split <;> rename_i h
  · rfl
  · split <;> rfl

theorem update_pending (st : RoundState) (msgs : List (List E)) (r : E) :
    (update st msgs r).pending = st.pending.drop 1 := by
  simp only [update]
  split
  · rename_i h
    have empty := List.head?_eq_none_iff.mp h
    simp [empty]
  · split <;> rfl

structure Intact {β : Type} (slots : OrdinarySlots β) (st out : RoundState) : Prop where
  reachable : slots.reachable out
  advice : out.advice = st.advice

theorem Intact.trans {β : Type} {slots : OrdinarySlots β} {st mid out : RoundState}
    (a : Intact slots st mid) (b : Intact slots mid out) : Intact slots st out :=
  ⟨b.reachable,b.advice.trans a.advice⟩

noncomputable def activeStep {β : Type} [Finite β] {C : List Ev → Set β} {L : Nat} {ε T : ENNReal}
    (stable : Stable C) (size : ∀ h, (C h).ncard ≤ L) (slots : OrdinarySlots β) (st : RoundState)
    (reachable : slots.reachable st) (value : E) (mode : Option E) (last : β → Polynomial E)
    (carry : β → Prop) (degree : ∀ q, (last q).natDegree ≤ 3)
    (budget : (2:ENNReal)⁻¹ ^ grindingBits 3 * ((L:ENNReal)*errE 3+T) ≤ ε) :
    Spec ((commonRound (some (value,mode))).run st)
      (Doomed C (fun q ↦ slots.holds st q ∧ Relation (mode.elim Mode.plain Mode.equality) value (last q) ∧ carry q))
      (fun out hist ↦ Intact slots st out.2 ∧
        Doomed C (fun q ↦ slots.holds out.2 q ∧ out.1.2 = (last q).eval out.1.1 ∧ carry q) hist) ε 0 T := by
  have common := joint stable size slots st (some (value,mode)) last carry reachable degree budget
  rw [parserLead_zero _ _ (phase_start _ _ (Or.inr rfl))] at common
  exact common.mono (fun _ h ↦ h) (fun out hist ⟨reach,data,actual,val,next,doomed⟩ ↦
    ⟨⟨reach,next ▸ update_advice st data.1 out.1.1⟩,Doomed.mono doomed fun q ⟨ord,eq,extra⟩ ↦
      ⟨ord,by simpa only [chiReply,Option.isSome_some,ite_true,eval_listPoly] using val.symm.trans eq,extra⟩⟩)
      le_rfl le_rfl le_rfl

noncomputable def ordinaryStep {β : Type} [Finite β] {C : List Ev → Set β} {L : Nat} {ε T : ENNReal}
    (stable : Stable C) (size : ∀ h, (C h).ncard ≤ L) (slots : OrdinarySlots β) (st : RoundState)
    (reachable : slots.reachable st) (live : (pairs st).any Prod.fst = true) (carry : β → Prop)
    (budget : (2:ENNReal)⁻¹ ^ grindingBits 3 * ((L:ENNReal)*errE 3+T) ≤ ε) :
    Spec ((commonRound none).run st) (Doomed C (fun q ↦ slots.holds st q ∧ carry q))
      (fun out hist ↦ Intact slots st out.2 ∧ out.2.pending = st.pending.drop 1 ∧
        Doomed C (fun q ↦ slots.holds out.2 q ∧ carry q) hist) ε 0 T := by
  have common := joint stable size slots st none (fun _ ↦ 0) carry reachable (by simp) budget
  rw [parserLead_zero _ _ (phase_start _ _ (Or.inl live))] at common
  exact common.mono (fun _ h ↦ Doomed.mono h fun q ⟨ord,_,other⟩ ↦ ⟨ord,other⟩)
    (fun out hist ⟨reach,data,actual,val,next,doomed⟩ ↦
      ⟨⟨reach,next ▸ update_advice st data.1 out.1.1⟩, next ▸ update_pending st data.1 out.1.1,
        Doomed.mono doomed fun q ⟨ord,other⟩ ↦
        ⟨ord,by simp [chiReply],other⟩⟩) le_rfl le_rfl le_rfl

end RCSModel.Soundness.KeccakCoupled
end
