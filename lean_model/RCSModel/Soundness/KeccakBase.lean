module

public import RCSModel.Soundness.KeccakInputOpening

/-! Native exceptional base from its coupled input claim to the actual two
tiled endpoint errors. The ordinary accumulator is carried across the
input sumcheck and the final matrix-projection record. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakInput

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open RCSModel.Standalone KeccakOutput KeccakEndpoints KeccakCoupled
open scoped ENNReal

noncomputable def closingSpecification {β : Type} [Finite β] {C : List Ev → Set β} {L : Nat} {ε T : ENNReal}
    (stable : Stable C) (size : ∀ hist, (C hist).ncard ≤ L) (slots : OrdinarySlots β)
    (record : RecordStable slots) (carry : β → Prop) {s : Standalone.Layout} (valid : s.valid = true)
    (keyOk : s.key.admissible = true) (words : β → Nat → UInt64) (p : Prefix) {cmp : Component} {count : UInt32}
    (active : Active s p.id cmp count) (num : p.count = count.toNat)
    (c : ChiClaim) (shape : KeccakTerminal.Shape (log2Ceil p.count-4) c)
    (st : RoundState) (reach : slots.reachable st) (native : st.advice = none)
    (budget : (L:ENNReal)*errE 2 ≤ ε) (tail : T ≤ ε) :
    Spec (closing s p c st)
      (Doomed C (fun q ↦ slots.holds st q ∧ KeccakTerminal.TrueClaim (initial s (words q) p.id)
        (log2Ceil p.count-4) c ∧ p.output.2 = Opening.endpointRead s (words q) p.output.1 ∧ carry q))
      (fun out hist ↦ slots.reachable out.2 ∧ out.2.advice = none ∧
        Doomed C (fun q ↦ slots.holds out.2 q ∧ EndpointsFit s (words q) out.1 ∧ carry q) hist) ε 0 T := by
  let half := c.pack.headD 0
  let high := c.pack.drop 1
  have pack : c.pack = half::high := by
    cases e : c.pack with
    | nil => have h := shape.2.1; rw [e] at h; simp at h
    | cons x xs => simp [half,high,e]
  let m := min 4 (log2Ceil p.count)
  have highWidth : high.length = log2Ceil p.count-4 := by simpa only
    [pack,List.length_cons,Nat.add_left_inj] using shape.2.1
  have fits : m=4 ∨ high.length=0 ∧ p.count≤2^m := by
    by_cases big : 4 ≤ log2Ceil p.count
    · exact .inl (Nat.min_eq_left big)
    · exact .inr ⟨by omega,by simpa only [m,Nat.min_eq_right (by omega : log2Ceil p.count ≤ 4)]
        using le_two_pow_log2Ceil p.count⟩
  let keep := fun q ↦ slots.holds st q ∧ p.output.2 = Opening.endpointRead s (words q) p.output.1 ∧ carry q
  have zero (q : β) : KeccakStates.ZeroPadding (initial s (words q) p.id) p.count := by
    simpa only [initial,active.count,num] using KeccakRewind.stages_zero
      (initialStates s (words q) p.id) count.toNat 0
  have reduce := sumcheckSpecification stable size keep (fun q ↦ initial s (words q) p.id) p.count m
    c.mu c.weights high half c.value zero (Nat.min_le_left ..) fits budget
  unfold closing
  refine (reduce.mono (fun _ bad ↦ Doomed.mono bad fun q ⟨χ,ord,rest⟩ ↦
    ⟨ord,by simpa only [KeccakTerminal.TrueClaim,pack,KeccakPacking.rotate,List.drop_succ_cons,
      List.drop_zero,List.take_succ_cons,List.take_zero,List.nil_append,highWidth] using χ,rest⟩)
    (fun _ _ ok ↦ ok) le_rfl le_rfl le_rfl).bind' fun res ↦ ?_
  rcases res with ⟨pt,v⟩
  by_cases len : pt.length = m+11
  · let wire := pt.drop m
    let factor := dot c.weights ((eqKernel wire).take 1600)
    let saved := KeccakProjection.record c wire factor st
    let truth := fun q ↦ v = summand m c.mu c.weights high half (initial s (words q) p.id) pt ∧ keep q
    refine ((doomRead stable truth tail).mono (fun _ h ↦ h.2) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind'
      fun input ↦ ?_
    rw [KeccakProjection.project_computed _ _ _ _ native]
    simp only [VerifierProgram.bind_eq,VerifierProgram.ret_bind]
    let ends := [p.output,(inputPoint s p c pt,input)]
    let goal := fun hist ↦ slots.reachable saved ∧ saved.advice = none ∧
      Doomed C (fun q ↦ slots.holds saved q ∧ EndpointsFit s (words q) ends ∧ carry q) hist
    have assertion : Spec (VerifierProgram.require (v = multilinearEval (c.mu.take (2^m)) (pt.take m) *
        factor * input)) (Doomed C truth) (fun _ ↦ goal) ε T T := by
      refine Spec.require fun _ bad checked ↦ ⟨(record st reach c wire factor).1,
        KeccakProjection.record_advice_none _ _ _ _ native,bad.mono fun q ⟨ord,both,other⟩ ↦ ?_⟩
      have output := sub_eq_zero.mp (both ⟨0,by simp [ends]⟩)
      have inputOk := sub_eq_zero.mp (both ⟨1,by simp [ends]⟩)
      change input = Opening.endpointRead s (words q) (inputPoint s p c pt) at inputOk
      refine ⟨?_,(record st reach c wire factor).2 q ord,output,other⟩
      rw [input_value valid keyOk (words q) p active num c shape half high pt pack len,← inputOk]
      exact checked
    refine assertion.bind' fun _ ↦ ?_
    exact (Spec.ret (Post := fun (out : List (LocalPoint × E) × RoundState) hist ↦
      slots.reachable out.2 ∧ out.2.advice = none ∧
      Doomed C (fun q ↦ slots.holds out.2 q ∧ EndpointsFit s (words q) out.1 ∧ carry q) hist)
      (ends,saved)).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · exact Spec.dead.mono (fun _ h ↦ len h.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

/-- The complete exceptional base, including its ordinary round updates.
The result has the same endpoint error predicate used by the tiled opener. -/
noncomputable def specification {β : Type} [Finite β] {C : List Ev → Set β} {L : Nat} {ε T : ENNReal}
    (stable : Stable C) (size : ∀ hist, (C hist).ncard ≤ L) (slots : OrdinarySlots β)
    (flush : FlushActive slots) (record : RecordStable slots) (carry : β → Prop)
    {s : Standalone.Layout} (valid : s.valid = true) (keyOk : s.key.admissible = true)
    (words : β → Nat → UInt64) (p : Prefix) {cmp : Component} {count : UInt32}
    (active : Active s p.id cmp count) (num : p.count = count.toNat)
    (shape : KeccakTerminal.Shape (log2Ceil p.count-4) p.claim)
    (st : RoundState) (reach : slots.reachable st) (native : st.advice = none)
    (productBudget : (2:ENNReal)⁻¹ ^ grindingBits (productBits-1) * ((L:ENNReal)*errE 46) ≤ ε)
    (roundBudget : (L:ENNReal)*errE 3 ≤ ε) (betaBudget : (L:ENNReal)*errE 2 ≤ ε) (tail : T ≤ ε) :
    Spec ((base s p).run st)
      (Doomed C (fun q ↦ slots.holds st q ∧ prefixClaims s (words q) p ∧ carry q))
      (fun out hist ↦ slots.reachable out.2 ∧ out.2.advice = none ∧
        Doomed C (fun q ↦ slots.holds out.2 q ∧ EndpointsFit s (words q) out.1 ∧ carry q) hist) ε 0 T := by
  let half := p.claim.pack.headD 0
  let high := p.claim.pack.drop 1
  have pack : p.claim.pack = half::high := by
    cases e : p.claim.pack with
    | nil => have h := shape.2.1; rw [e] at h; simp at h
    | cons x xs => simp [half,high,e]
  have hlen : high.length = log2Ceil p.count-4 := by simpa only
    [pack,List.length_cons,Nat.add_left_inj] using shape.2.1
  have useCount : (s.statement.counts.getD p.id 0).toNat = p.count := (congrArg _ active.count).trans num.symm
  let keep := fun q ↦ p.output.2 = Opening.endpointRead s (words q) p.output.1 ∧ carry q
  have zero (q : β) : KeccakStates.ZeroPadding (initial s (words q) p.id) p.count := by
    simpa only [initial,useCount] using KeccakRewind.stages_zero (initialStates s (words q) p.id) p.count 0
  have reduced := KeccakCoupled.specification stable size slots flush record keep
    (fun q ↦ initial s (words q) p.id) p.count 0 p.claim half high pack zero shape.1 shape.weights_length
    (by rw [hlen]; exact count_fits_pack _) st reach native productBudget roundBudget (T := 0)
    (by simpa only [add_zero] using betaBudget)
  rw [base_run]
  refine (reduced.mono (fun _ doom ↦ Doomed.mono doom fun q ⟨ord,χ,opened,kept⟩ ↦
    ⟨ord,⟨opened,by simpa only [hlen,initial,useCount,KeccakRewind.stages] using χ⟩,kept⟩)
    (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun out ↦ ?_
  by_cases ready : slots.reachable out.2 ∧ out.2.advice = none ∧ KeccakTerminal.Shape (log2Ceil p.count-4) out.1
  · exact (closingSpecification stable size slots record carry valid keyOk words p active num out.1 ready.2.2
      out.2 ready.1 ready.2.1 betaBudget tail).mono (fun _ h ↦ by simpa only [hlen] using h.2.2.2)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · exact Spec.dead.mono (fun _ h ↦ ready ⟨h.1,h.2.1,hlen ▸ h.2.2.1⟩) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

end RCSModel.Soundness.KeccakInput
end
