module

public import RCSModel.Soundness.KeccakSelected

/-! The actual native prefix for an active Keccak component: one randomized
output query followed by eleven private χ rounds. Its remaining χ claim is
on the state immediately after round zero of each segment. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakOutput

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open RCSModel.Standalone KeccakEndpoints
open scoped ENNReal

theorem prefix_run {s : Standalone.Layout} {id : Nat} {c : Component} {n : UInt32}
    (selected : Selected s id c n) (st : RoundState) :
    (readPrefix s).run st = (do
      let head ← firstProgram s id (log2Ceil n.toNat)
      let last ← (KeccakRewind.rewind n.toNat 1 11 head.2).run st
      return (some ⟨id,n.toNat,(head.1,head.2.value),last.1⟩,last.2)) := by
  rw [selected_prefix s id c n selected]
  have loop (first : ChiClaim) :
      (List.range 11).reverse.foldlM (fun q d ↦ chiRound n.toNat (d+1) false q) first =
        KeccakRewind.rewind n.toNat 1 11 first := by
    rw [KeccakRewind.rewind_eq]; simp only [Nat.add_comm 1]
  simp only [loop,StateT.run_bind,StateT.run_liftM,StateT.run_pure,bind_assoc,pure_bind]

def trueReceipts {s : Standalone.Layout} (id : Nat) (fits : 52 ≤ s.key.tupleWords)
    (words : Nat → UInt64) : Prop :=
  ∀ y < (s.statement.counts.getD id 0).toNat, (R1CSKeccakPermCS.keccakComponent id.toUInt64 fits).relation
    ⟨Fin.elim0,fun _ ↦ receipt s words id y⟩

def prefixClaims (s : Standalone.Layout) (words : Nat → UInt64) (p : Prefix) : Prop :=
  p.output.2 = Opening.endpointRead s words p.output.1 ∧
    KeccakTerminal.TrueClaim (KeccakRewind.stages (initialStates s words p.id) p.count 1)
      (log2Ceil p.count-4) p.claim

/-- The two accepted claims of the concrete prefix are necessary jointly:
one opens the tiled output, the other enters the coupled base at its real height. -/
noncomputable def prefixSpecification {β : Type} [Finite β] {C : List Ev → Set β} {L : Nat} {ε T : ENNReal}
    (stable : Stable C) (size : ∀ hist, (C hist).ncard ≤ L) (carry : β → Prop)
    {s : Standalone.Layout} (valid : s.valid = true) (keyOk : s.key.admissible = true)
    (words : β → Nat → UInt64) {id : Nat} {c : Component} {n : UInt32} (selected : Selected s id c n)
    (st : RoundState) (native : st.advice = none)
    (queryBudget : (2:ENNReal)⁻¹ ^ grindingBits (log2Ceil n.toNat+12) *
      ((L:ENNReal)*errE (log2Ceil n.toNat+12)) ≤ ε)
    (productBudget : (2:ENNReal)⁻¹ ^ grindingBits (productBits-1) * ((L:ENNReal)*errE 46) ≤ ε)
    (roundBudget : (L:ENNReal)*errE 3 ≤ ε) (betaBudget : (L:ENNReal)*errE 2+T ≤ ε) :
    Spec ((readPrefix s).run st)
      (Doomed C (fun q ↦ trueReceipts id (active_of_selected keyOk valid selected).fitsBus (words q) ∧ carry q))
      (fun out hist ↦ ∃ p, out.1 = some p ∧ p.id = id ∧ p.count = n.toNat ∧
        KeccakTerminal.Shape (log2Ceil n.toNat-4) p.claim ∧ out.2.advice = none ∧
        Doomed C (fun q ↦ prefixClaims s (words q) p ∧ carry q) hist) ε
      (if grindingBits (log2Ceil n.toNat+12) = 0 then (L:ENNReal)*errE (log2Ceil n.toNat+12) else 0) T := by
  let info := active_of_selected keyOk valid selected
  rw [prefix_run selected st]
  have init := firstSpecification (ε := ε) (T := 0) stable size carry valid keyOk words info.component info.keccak
    info.fitsBus (log2Ceil n.toNat) (by rw [info.count]; exact le_two_pow_log2Ceil _)
    info.fitsWire info.fitsInstance info.fitsId (by simpa only [add_zero] using queryBudget) zero_le
  simp only [add_zero] at init
  refine init.bind' fun head ↦ ?_
  by_cases shape : KeccakTerminal.Shape (log2Ceil n.toNat-4) head.2
  · let retain := fun q ↦ head.2.value = Opening.endpointRead s (words q) head.1 ∧ carry q
    have steps := KeccakRewind.stagesSpecification stable size retain (fun q ↦ initialStates s (words q) id)
      n.toNat (log2Ceil n.toNat-4) 1 11 (count_fits_pack n.toNat) productBudget roundBudget betaBudget
      head.2 shape st native
    refine (steps.mono (fun _ before ↦ Doomed.mono before.2 fun q ⟨χ,opened,other⟩ ↦
      ⟨⟨opened,by simpa only [info.count] using χ⟩,other⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun last ↦ ?_
    refine (Spec.ret (some (⟨id,n.toNat,(head.1,head.2.value),last.1⟩ : Prefix),last.2)).mono ?_
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    intro hist h
    exact ⟨_,rfl,rfl,rfl,h.1,h.2.1,Doomed.mono h.2.2 fun q ⟨⟨opened,χ⟩,other⟩ ↦ ⟨χ,opened,other⟩⟩
  · exact Spec.dead.mono (fun _ before ↦ shape before.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

end RCSModel.Soundness.KeccakOutput
end
