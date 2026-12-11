module

public import RCSModel.Soundness.KeccakPackDraw

/-! Iteration of native χ draws. The read values and accumulated coordinates
are those returned by the actual `forIn` loop on the shared verifier state. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakCoupled

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open RCSModel.Standalone
open scoped ENNReal

def iterate {α : Type} (draw : α → E → Checks (E × E)) (items : List α)
    (v : E) (pre : List E) : Checks (E × List E) :=
  forIn items (v,pre) fun item acc ↦ do
    let (r,w) ← draw item acc.1
    return .yield (w,acc.2++[r])

noncomputable def loopSpec {α β : Type} {C : List Ev → Set β} {ε : ENNReal}
    (slots : OrdinarySlots β) (all : List α) (draw : α → E → Checks (E × E))
    (F : β → List E → E) (carry : β → Prop)
    (one : ∀ (pre : List E) (less : pre.length < all.length) (v : E) (st : RoundState), slots.reachable st →
      Spec ((draw all[pre.length] v).run st)
        (Doomed C (fun q ↦ slots.holds st q ∧ v = F q pre ∧ carry q))
        (fun out hist ↦ Intact slots st out.2 ∧ Doomed C
          (fun q ↦ slots.holds out.2 q ∧ out.1.2 = F q (pre++[out.1.1]) ∧ carry q) hist) ε 0 0)
    (rest : List α) (pre : List E) (v : E) (st : RoundState) (reachable : slots.reachable st)
    (length : pre.length + rest.length = all.length) (suffix : all.drop pre.length = rest) :
    Spec ((iterate draw rest v pre).run st) (Doomed C (fun q ↦ slots.holds st q ∧ v = F q pre ∧ carry q))
      (fun out hist ↦ Intact slots st out.2 ∧ out.1.2.length = all.length ∧
        Doomed C (fun q ↦ slots.holds out.2 q ∧ out.1.1 = F q out.1.2 ∧ carry q) hist) ε 0 0 := by
  induction rest generalizing pre st v with
  | nil =>
    simp only [iterate,List.forIn_nil,StateT.run_pure]
    exact (Spec.ret ((v,pre),st)).mono (fun _ h ↦ ⟨⟨reachable,rfl⟩,by simpa using length,h⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  | cons item rest ih =>
    simp only [List.length_cons] at length
    have less : pre.length < all.length := by omega
    rw [List.drop_eq_getElem_cons less,List.cons.injEq] at suffix
    have step := one pre less v st reachable
    rw [suffix.1] at step
    simp only [iterate,List.forIn_cons,bind_assoc,pure_bind,StateT.run_bind]
    refine step.bind' fun res ↦ ?_
    by_cases ready : Intact slots st res.2
    · exact (ih (pre++[res.1.1]) res.1.2 res.2 ready.reachable (by simp; omega)
        (by simpa only [List.length_append,List.length_singleton] using suffix.2)).mono
        (fun _ h ↦ h.2) (fun _ _ h ↦ ⟨ready.trans h.1,h.2⟩) le_rfl le_rfl le_rfl
    · exact Spec.dead.mono (fun _ h ↦ ready h.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

end RCSModel.Soundness.KeccakCoupled
end
