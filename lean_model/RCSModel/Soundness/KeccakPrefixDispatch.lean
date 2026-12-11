module

public import RCSModel.Soundness.KeccakReceiptSelection

/-! The complete native dispatcher for exceptional receipts. The absent
branch is a pure return, so it inherits the next phase's leading allowance. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakOutput

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open RCSModel.Standalone
open scoped ENNReal

def chosen (s : Standalone.Layout) :=
  (s.key.components.zip s.statement.counts).zipIdx.find? (fun ((c,n),_) ↦ c.keccak && n != 0)

noncomputable def prefixLead (s : Standalone.Layout) (L : Nat) (T : ENNReal) : ENNReal :=
  match chosen s with
  | none => T
  | some ((_,n),_) => let w := log2Ceil n.toNat+12; if grindingBits w = 0 then (L:ENNReal)*errE w else 0

def Ready (s : Standalone.Layout) : Option Prefix → Prop
  | none => chosen s = none
  | some p => ∃ c n, Active s p.id c n ∧ p.count=n.toNat ∧
      KeccakTerminal.Shape (log2Ceil p.count-4) p.claim

def claims (s : Standalone.Layout) (words : Nat → UInt64) : Option Prefix → Prop
  | none => True
  | some p => prefixClaims s words p

noncomputable def dispatchSpecification {β : Type} [Finite β] {C : List Ev → Set β} {L : Nat} {ε T : ENNReal}
    (stable : Stable C) (size : ∀ hist, (C hist).ncard ≤ L) (carry : β → Prop)
    {s : Standalone.Layout} (valid : s.valid = true) (keyOk : s.key.admissible = true)
    (words : β → Nat → UInt64) (st : RoundState) (native : st.advice = none)
    (queryBudget : ∀ id c n, Selected s id c n →
      (2:ENNReal)⁻¹ ^ grindingBits (log2Ceil n.toNat+12) * ((L:ENNReal)*errE (log2Ceil n.toNat+12)) ≤ ε)
    (productBudget : (2:ENNReal)⁻¹ ^ grindingBits (productBits-1) * ((L:ENNReal)*errE 46) ≤ ε)
    (roundBudget : (L:ENNReal)*errE 3 ≤ ε) (betaBudget : (L:ENNReal)*errE 2+T ≤ ε) :
    Spec ((readPrefix s).run st)
      (Doomed C (fun q ↦ allReceipts s (words q) ∧ carry q))
      (fun out hist ↦ Ready s out.1 ∧ out.2.advice = none ∧ ordinaryPart out.2 = ordinaryPart st ∧
        Doomed C (fun q ↦ claims s (words q) out.1 ∧ carry q) hist) ε (prefixLead s L T) T := by
  cases h : chosen s with
  | none =>
    have eq : (readPrefix s).run st = .ret (none,st) := by
      unfold chosen at h
      simp [readPrefix,h,StateT.run_pure,VerifierProgram.pure_eq]
    rw [eq]
    simp only [prefixLead,h]
    refine (Spec.ret (none,st)).mono (fun _ bad ↦ ?_) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    exact ⟨h,native,rfl,bad.mono fun q ⟨_,other⟩ ↦ ⟨all_of_no_selected (words q) h,other⟩⟩
  | some item =>
    rcases item with ⟨⟨c,n⟩,id⟩
    have sel : Selected s id c n := h
    let info := active_of_selected keyOk valid sel
    have cert := ProgramSpec.withPossible (prefixSpecification stable size carry valid keyOk words sel st native
      (queryBudget _ _ _ sel) productBudget roundBudget betaBudget)
    simp only [prefixLead,h]
    refine cert.mono (fun _ bad ↦ bad.mono fun q ⟨ok,other⟩ ↦
      ⟨(all_of_selected keyOk info (words q)).mp ok,other⟩) ?_ le_rfl le_rfl le_rfl
    intro out hist good
    obtain ⟨can,p,val,idEq,countEq,shape,native',doom⟩ := good
    refine ⟨?_,native',(prefix_state s st native out can).2,?_⟩
    · rw [val]
      exact ⟨c,n,idEq ▸ info,countEq,countEq ▸ shape⟩
    · simpa only [val,claims] using doom

end RCSModel.Soundness.KeccakOutput
end
