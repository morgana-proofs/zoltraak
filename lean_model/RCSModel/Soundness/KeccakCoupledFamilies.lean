module

public import RCSModel.Soundness.KeccakCoupledLoop

/-! Coupled pack and wire loops specialized to the actual χ polynomials on
each candidate's states. The final evaluations use the native point order. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakCoupled

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open RCSModel.Standalone SharedChallenge KeccakSharedFamilies
open scoped ENNReal

def packLoop (point : List E) (v : E) : Checks (E × List E) :=
  iterate (fun (p : E × Nat) x ↦ drawChi true (p.2 == 0) false x (some p.1)) point.zipIdx v []

def wireLoop (v : E) : Checks (E × List E) :=
  iterate (fun (_ : Nat) x ↦ drawChi true false true x none) (List.range 11) v []

noncomputable def packSpec {β : Type} [Finite β] {C : List Ev → Set β} {L : Nat} {ε : ENNReal}
    (stable : Stable C) (size : ∀ h, (C h).ncard ≤ L) (slots : OrdinarySlots β) (carry : β → Prop)
    (states : β → States) (xi : E) (weights high : List E) (half v : E) (st : RoundState)
    (reachable : slots.reachable st) (budget : (L:ENNReal)*errE 3 ≤ ε) :
    Spec ((packLoop (half::high) v).run st)
      (Doomed C (fun q ↦ slots.holds st q ∧ v = (Gpoly (states q) high.length (high++[half]) weights).eval xi ∧ carry q))
      (fun out hist ↦ Intact slots st out.2 ∧ out.1.2.length = high.length+1 ∧ Doomed C
        (fun q ↦ slots.holds out.2 q ∧ out.1.1 = gt (states q) high.length xi weights
          (KeccakPacking.rotate out.1.2) ∧ carry q) hist) ε 0 0 := by
  let point := half::high
  let draw := fun (p : E × Nat) x ↦ drawChi true (p.2 == 0) false x (some p.1)
  let F := fun q ↦ KeccakPacking.family (states q) high.length xi weights point
  have one (pre : List E) (short : pre.length < point.zipIdx.length) (x : E) (st : RoundState)
      (ready : slots.reachable st) : Spec ((draw point.zipIdx[pre.length] x).run st)
        (Doomed C (fun q ↦ slots.holds st q ∧ x = F q pre ∧ carry q))
        (fun out hist ↦ Intact slots st out.2 ∧ Doomed C
          (fun q ↦ slots.holds out.2 q ∧ out.1.2 = F q (pre++[out.1.1]) ∧ carry q) hist) ε 0 0 := by
    have less : pre.length < point.length := by simpa using short
    let last := fun q ↦ packPolynomial (states q) high.length xi weights point pre less
    have step := packDraw stable size slots st ready (point.zipIdx[pre.length].2 == 0) x point[pre.length]
      last carry (fun q ↦ (pack_degree _ _ _ _ _ _ less).trans (by decide)) budget
    simp only [List.getElem_zipIdx] at step ⊢
    apply step.mono (hε := le_rfl) (hL := le_rfl) (hT := le_rfl)
    · exact fun _ h ↦ Doomed.mono h fun q ⟨ord,r,other⟩ ↦ ⟨ord,(pack_relation _ _ _ _ _ _ less x).mp r,other⟩
    · exact fun _ _ h ↦ ⟨h.1,Doomed.mono h.2 fun q ⟨ord,val,other⟩ ↦
        ⟨ord,val.trans (pack_eval _ _ _ _ _ _ less _).symm,other⟩⟩
  unfold packLoop
  apply (loopSpec slots point.zipIdx draw F carry one point.zipIdx [] v st reachable (by simp) rfl).mono
    (hε := le_rfl) (hL := le_rfl) (hT := le_rfl)
  · exact fun _ doom ↦ Doomed.mono doom fun q ⟨ord,val,other⟩ ↦
      ⟨ord,val.trans (KeccakPacking.family_nil (states q) xi weights high half),other⟩
  · rintro out hist ⟨intact,width,doom⟩
    have full : out.1.2.length = point.length := by simpa using width
    exact ⟨intact,full,Doomed.mono doom fun q ⟨ord,val,other⟩ ↦
      ⟨ord,val.trans (KeccakPacking.family_full _ _ _ _ _ _ full).symm,other⟩⟩

noncomputable def wireSpec {β : Type} [Finite β] {C : List Ev → Set β} {L : Nat} {ε : ENNReal}
    (stable : Stable C) (size : ∀ h, (C h).ncard ≤ L) (slots : OrdinarySlots β) (active : FlushActive slots)
    (carry : β → Prop) (states : β → States) (packBits : Nat) (xi : E) (weights pack : List E) (v : E)
    (st : RoundState) (reachable : slots.reachable st) (budget : (L:ENNReal)*errE 3 ≤ ε) :
    Spec ((wireLoop v).run st)
      (Doomed C (fun q ↦ slots.holds st q ∧ v = gt (states q) packBits xi weights (KeccakPacking.rotate pack) ∧ carry q))
      (fun out hist ↦ Intact slots st out.2 ∧ out.1.2.length = 11 ∧ Doomed C
        (fun q ↦ slots.holds out.2 q ∧ out.1.1 = phi (states q) packBits xi weights (KeccakPacking.rotate pack)
          out.1.2 ∧ carry q) hist) ε 0 0 := by
  let F := fun q ↦ FX (states q) packBits xi weights (KeccakPacking.rotate pack)
  let draw := fun (_ : Nat) (x : E) ↦ drawChi true false true x none
  have one (pre : List E) (short : pre.length < (List.range 11).length) (x : E) (st : RoundState)
      (ready : slots.reachable st) : Spec ((draw (List.range 11)[pre.length] x).run st)
        (Doomed C (fun q ↦ slots.holds st q ∧ x = F q pre ∧ carry q))
        (fun out hist ↦ Intact slots st out.2 ∧ Doomed C
          (fun q ↦ slots.holds out.2 q ∧ out.1.2 = F q (pre++[out.1.1]) ∧ carry q) hist) ε 0 0 := by
    have less : pre.length < 11 := by simpa using short
    let last := fun q ↦ wirePolynomial (states q) packBits xi weights pack pre less
    have step := wireStep stable size slots active st ready x carry last (fun q ↦ wire_degree _ _ _ _ _ _ less) budget
    apply step.mono (hε := le_rfl) (hL := le_rfl) (hT := le_rfl)
    · exact fun _ h ↦ Doomed.mono h fun q ⟨ord,r,other⟩ ↦ ⟨ord,(wire_relation _ _ _ _ _ _ less x).mp r,other⟩
    · exact fun _ _ h ↦ ⟨h.1,Doomed.mono h.2 fun q ⟨ord,val,other⟩ ↦
      ⟨ord,val.trans (wire_eval _ _ _ _ _ _ less _).symm,other⟩⟩
  unfold wireLoop
  apply (loopSpec slots (List.range 11) draw F carry one (List.range 11) [] v st reachable (by simp) rfl).mono
    (hε := le_rfl) (hL := le_rfl) (hT := le_rfl)
  · exact fun _ doom ↦ Doomed.mono doom fun q ⟨ord,val,other⟩ ↦ ⟨ord,val.trans (FX_nil ..),other⟩
  · rintro out hist ⟨intact,width,doom⟩
    have full : out.1.2.length = 11 := by simpa using width
    exact ⟨intact,full,Doomed.mono doom fun q ⟨ord,val,other⟩ ↦
      ⟨ord,val.trans (FX_full _ _ _ _ _ _ full).symm,other⟩⟩

end RCSModel.Soundness.KeccakCoupled
end
