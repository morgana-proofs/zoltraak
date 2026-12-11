module

public import RCSModel.Soundness.KeccakCoupledFamilies
public import RCSModel.Soundness.KeccakPrefix

/-! The deployed height-zero χ round. It shares instance and wire challenges
with the ordinary proof, retaining the live ordinary assertions on each state. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakCoupled

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open RCSModel.Standalone
open scoped ENNReal

/-- Recording a projection only appends to the matrix obligation list and
advances the optional advice cursor. A schedule invariant can ignore both. -/
def RecordStable {β : Type} (slots : OrdinarySlots β) : Prop :=
  ∀ st, slots.reachable st → ∀ claim point v,
    slots.reachable (KeccakProjection.record claim point v st) ∧
    ∀ q, slots.holds (KeccakProjection.record claim point v st) q → slots.holds st q

theorem run (count depth : Nat) (claim : ChiClaim) (st : RoundState) :
    (chiRound count depth true claim).run st = (do
      let res ← KeccakProduct.program count depth claim
      let packed ← (packLoop claim.pack res.2).run st
      let wire ← (wireLoop packed.1.1).run packed.2
      (KeccakTerminal.nativeTerminal claim res.1 packed.1.2 wire.1.2 wire.1.1).run wire.2) := by
  rw [KeccakProduct.chiRound_eq]
  simp only [StateT.run_bind,StateT.run_liftM,bind_assoc,pure_bind]
  apply congrArg (fun f ↦ (KeccakProduct.program count depth claim).bind f)
  funext res
  rfl

noncomputable def specification {β : Type} [Finite β] {C : List Ev → Set β} {L : Nat} {ε T : ENNReal}
    (stable : Stable C) (size : ∀ h, (C h).ncard ≤ L) (slots : OrdinarySlots β)
    (active : FlushActive slots) (record : RecordStable slots) (carry : β → Prop) (states : β → States)
    (count depth : Nat) (claim : ChiClaim) (half : E) (high : List E) (point : claim.pack = half::high)
    (zeros : ∀ q, KeccakStates.ZeroPadding (states q) count) (width : claim.mu.length = 16)
    (wide : claim.weights.length = 1600) (fits : count ≤ 16*2^high.length) (st : RoundState)
    (reach : slots.reachable st) (native : st.advice = none)
    (productBudget : (2:ENNReal)⁻¹ ^ grindingBits (productBits-1) * ((L:ENNReal)*errE 46) ≤ ε)
    (roundBudget : (L:ENNReal)*errE 3 ≤ ε) (betaBudget : (L:ENNReal)*errE 2+T ≤ ε) :
    Spec ((chiRound count depth true claim).run st)
      (Doomed C (fun q ↦ slots.holds st q ∧
        KeccakTerminal.TrueClaim (KeccakStates.after (states q) count depth) high.length claim ∧ carry q))
      (fun out hist ↦ slots.reachable out.2 ∧ out.2.advice = none ∧ KeccakTerminal.Shape high.length out.1 ∧
        Doomed C (fun q ↦ slots.holds out.2 q ∧ KeccakTerminal.TrueClaim (states q) high.length out.1 ∧ carry q) hist)
      ε 0 T := by
  rw [run]
  let keep := fun q ↦ slots.holds st q ∧ carry q
  have product := KeccakStates.productSpecification stable size keep states count depth claim half high point zeros
    width (by omega) fits productBudget
  refine (product.mono (fun _ doom ↦ Doomed.mono doom fun q ⟨correct,ord,other⟩ ↦
    ⟨ord,by simpa only [KeccakTerminal.TrueClaim,point,KeccakPacking.rotate,List.drop_succ_cons,List.drop_zero,
      List.take_succ_cons,List.take_zero,List.nil_append,KeccakStates.value_eq_claimSum] using correct,other⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun res ↦ ?_
  rw [point]
  refine ((packSpec stable size slots carry states res.1 claim.weights high half res.2 st reach roundBudget).mono
    (fun _ doom ↦ Doomed.mono doom fun q ⟨ord,val,other⟩ ↦ ⟨by simpa only
      [KeccakProduct.honestPolynomial,KeccakProduct.donorPoint,point,List.drop_succ_cons,List.drop_zero,
        List.headD_cons] using val,ord,other⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun packed ↦ ?_
  by_cases packReady : Intact slots st packed.2 ∧ packed.1.2.length = high.length+1
  · refine ((wireSpec stable size slots active carry states high.length res.1 claim.weights packed.1.2
      packed.1.1 packed.2 packReady.1.reachable roundBudget).mono (fun _ h ↦ h.2.2) (fun _ _ h ↦ h)
      le_rfl le_rfl le_rfl).bind' fun wire ↦ ?_
    by_cases wireReady : Intact slots packed.2 wire.2 ∧ wire.1.2.length = 11
    · have intact := packReady.1.trans wireReady.1
      have computed := intact.advice.trans native
      let kept := fun q ↦ slots.holds wire.2 q ∧ carry q
      rw [KeccakTerminal.nativeTerminal_eq _ _ _ _ _ wire.2 computed]
      have terminal := ProgramSpec.withPossible (KeccakTerminal.specification stable size kept states high.length
        res.1 claim.weights packed.1.2 wire.1.2 wire.1.1 wireReady.2 wide betaBudget)
      refine (terminal.mono (fun _ h ↦ Doomed.mono h.2.2 fun q ⟨χ,ord,other⟩ ↦ ⟨ord,χ,other⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun next ↦ ?_
      let v := dot claim.weights ((eqKernel wire.1.2).take 1600)
      have saved := record wire.2 intact.reachable claim wire.1.2 v
      refine (Spec.ret (next,KeccakProjection.record claim wire.1.2 v wire.2)).mono ?_
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
      intro hist h
      refine ⟨saved.1,KeccakProjection.record_advice_none _ _ _ _ computed,?_,
        Doomed.mono h.2 fun q ⟨ord,χ,other⟩ ↦ ⟨χ,saved.2 q ord,other⟩⟩
      exact KeccakTerminal.returned_shape _ _ _ _ _ _ packReady.2 wireReady.2 _ h.1
    · exact Spec.dead.mono (fun _ h ↦ wireReady ⟨h.1,h.2.1⟩) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  · exact Spec.dead.mono (fun _ h ↦ packReady ⟨h.1,h.2.1⟩) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

end RCSModel.Soundness.KeccakCoupled
end
