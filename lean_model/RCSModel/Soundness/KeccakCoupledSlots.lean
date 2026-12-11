module

public import RCSModel.Soundness.KeccakSharedSlot

/-! Joint semantics of a deployed common round. The ordinary-slot predicate
is indexed by the real native state, so it can use the current axis, the
remaining coordinates, the target vector and the frozen slots. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakCoupled

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open RCSModel.Standalone RCSModel.VerifierProgramLogic
open SharedChallenge SharedStep SharedMessages SharedCertificate KeccakSharedSlot Polynomial
open scoped ENNReal

def pairs (st : RoundState) := (liveFlags st).zip st.target
theorem pairs_eq (st : RoundState) : pairs st = (liveFlags st).zip st.target := rfl

abbrev OIndex (st : RoundState) := Fin (pairs st).length

def includeOrdinary (st : RoundState) (χ : Option (E × Option E)) (i : OIndex st) : Indices st χ :=
  ⟨i.val,by
    simp only [descriptors,List.length_append,List.length_map,List.length_singleton]
    exact Nat.lt_succ_of_lt i.isLt⟩

theorem descriptor_ordinary (st : RoundState) (χ : Option (E × Option E)) (i : OIndex st) :
    descriptor st χ (includeOrdinary st χ i) = ordinaryDescriptor (pairs st)[i.val] := by
  simp [descriptor,includeOrdinary,descriptors,← pairs_eq,List.getD_eq_getElem?_getD,
    List.getElem?_append,i.isLt]

theorem reported_ordinary (st : RoundState) (χ : Option (E × Option E)) (i : OIndex st)
    (data : List (List E) × List E) (actual : PossibleReturn (readPhase st χ) data) :
    reported st χ data (includeOrdinary st χ i) =
      (ordinaryReplies (pairs st) data.1).getD i.val 0 := by
  have len := (metadata st χ data actual).length_eq
  simp only [descriptors,replies,← pairs_eq,List.length_append,List.length_singleton,List.length_map,
    Nat.add_left_inj] at len
  have inside : i.val < (ordinaryReplies (pairs st) data.1).length := len ▸ i.isLt
  simp [reported,includeOrdinary,replies,← pairs_eq,List.getD_eq_getElem?_getD,
    List.getElem?_append,inside]

/-- Ordinary slots provide their state-aligned honest cubics. At the beginning
of a round the split equations imply the current predicate. After the common
draw the next predicate implies their individual evaluation equations. -/
structure OrdinarySlots (β : Type) where
  reachable : RoundState → Prop
  preserves : ∀ st χ data, reachable st → PossibleReturn (readPhase st χ) data → ∀ r,
    reachable (update st data.1 r)
  holds : RoundState → β → Prop
  polynomial : (st : RoundState) → β → OIndex st → Polynomial E
  degree : ∀ st, reachable st → ∀ q i, (polynomial st q i).natDegree ≤ 3
  split : ∀ st, reachable st → ∀ q, (∀ i : OIndex st, Relation (ordinaryDescriptor (pairs st)[i.val]).1
    (ordinaryDescriptor (pairs st)[i.val]).2 (polynomial st q i)) → holds st q
  fold : ∀ st χ data, reachable st → PossibleReturn (readPhase st χ) data → ∀ r q,
    holds (update st data.1 r) q → ∀ i : OIndex st,
      ((ordinaryReplies (pairs st) data.1).getD i.val 0).eval r = (polynomial st q i).eval r

noncomputable def attach {β : Type} (slots : OrdinarySlots β) (st : RoundState) (χ : Option (E × Option E))
    (last : β → Polynomial E) (q : β) (i : Indices st χ) : Polynomial E :=
  if hi : i.val < (pairs st).length then slots.polynomial st q ⟨i.val,hi⟩ else last q

theorem attach_ordinary {β : Type} (slots : OrdinarySlots β) (st : RoundState) (χ : Option (E × Option E))
    (last : β → Polynomial E) (q : β) (i : OIndex st) :
    attach slots st χ last q (includeOrdinary st χ i) = slots.polynomial st q i := by
  simp [attach,includeOrdinary,i.isLt]

theorem attach_chi {β : Type} (slots : OrdinarySlots β) (st : RoundState) (χ : Option (E × Option E))
    (last : β → Polynomial E) (q : β) : attach slots st χ last q (chiIndex st χ) = last q := by
  simp [attach,chiIndex,← pairs_eq]

theorem cases_index (st : RoundState) (χ : Option (E × Option E)) (i : Indices st χ) :
    (∃ j, i = includeOrdinary st χ j) ∨ i = chiIndex st χ := by
  by_cases hi : i.val < (pairs st).length
  · exact Or.inl ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
  · apply Or.inr
    have dim := i.isLt
    simp [descriptors,← pairs_eq] at dim
    apply Fin.ext
    change i.val = (pairs st).length
    omega

theorem reported_last (st : RoundState) (χ : Option (E × Option E)) (data : List (List E) × List E)
    (actual : PossibleReturn (readPhase st χ) data) :
    reported st χ data (chiIndex st χ) = chiReply χ data.2 := by
  have size := (metadata st χ data actual).length_eq
  simp only [descriptors,replies,← pairs_eq,List.length_append,List.length_singleton,List.length_map,
    Nat.add_left_inj] at size
  simp [reported,replies,chiIndex,← pairs_eq,size,List.getD_eq_getElem?_getD,List.getElem?_append]

noncomputable def joint {β : Type} [Finite β] {C : List Ev → Set β} {L : Nat} {ε T : ENNReal}
    (stable : Stable C) (size : ∀ h, (C h).ncard ≤ L) (slots : OrdinarySlots β)
    (st : RoundState) (χ : Option (E × Option E)) (last : β → Polynomial E) (carry : β → Prop)
    (reachable : slots.reachable st) (degree : ∀ q, (last q).natDegree ≤ 3)
    (budget : (2:ENNReal)⁻¹ ^ grindingBits 3 * ((L:ENNReal)*errE 3+T) ≤ ε) :
    Spec ((commonRound χ).run st)
      (Doomed C (fun q ↦ slots.holds st q ∧ Relation (chiDescriptor χ).1 (chiDescriptor χ).2 (last q) ∧ carry q))
      (fun out hist ↦ slots.reachable out.2 ∧ ∃ data, PossibleReturn (readPhase st χ) data ∧
        out.1.2 = polyEval data.2 out.1.1 ∧ out.2 = update st data.1 out.1.1 ∧
        Doomed C (fun q ↦ slots.holds out.2 q ∧ (chiReply χ data.2).eval out.1.1 = (last q).eval out.1.1 ∧ carry q) hist)
      ε (parserLead (readPhase st χ) (if grindingBits 3 = 0 then (L:ENNReal)*errE 3+T else 0)) T := by
  have deg q i : (attach slots st χ last q i).natDegree ≤ 3 := by
    rcases cases_index st χ i with ⟨j,rfl⟩ | rfl
    · rw [attach_ordinary]; exact slots.degree st reachable q j
    · rw [attach_chi]; exact degree q
  apply (SharedCertificate.specification stable size st χ (attach slots st χ last) carry deg budget).mono
    (hε := le_rfl) (hL := le_rfl) (hT := le_rfl)
  · intro hist doomed
    exact Doomed.mono doomed fun q alive ↦ ⟨slots.split st reachable q (fun i ↦ by
      simpa only [descriptor_ordinary,attach_ordinary] using alive.1 (includeOrdinary st χ i)),
      by simpa only [descriptor_chi,attach_chi] using alive.1 (chiIndex st χ),alive.2⟩
  · rintro out hist ⟨data,actual,value,state,doomed⟩
    refine ⟨state ▸ slots.preserves st χ data reachable actual out.1.1,
      data,actual,value,state,Doomed.mono doomed fun q ⟨ord,chi,other⟩ ↦ ⟨?_,other⟩⟩
    intro i
    rcases cases_index st χ i with ⟨j,rfl⟩ | rfl
    · rw [attach_ordinary,reported_ordinary st χ j data actual]
      exact slots.fold st χ data reachable actual out.1.1 q (state ▸ ord) j
    · rwa [attach_chi,reported_last st χ data actual]

end RCSModel.Soundness.KeccakCoupled
end
