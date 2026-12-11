module

public import RCSModel.Soundness.KeccakChildReplay

/-! The ordinary gate verifier shares Keccak challenges but never reads the
matrix-advice cursor. Its actual two schedules replay, including initial
targets, warm-up rounds and the final drain of pending coordinates. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakReplay

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open RCSModel.Standalone KeccakCoupled

private theorem inspect {α : Type} (body : RoundState → Checks α) (same : ∀ s, body (native s)=body s)
    (ok : ∀ s, Replays (body s)) : Replays (get >>= body) := by
  intro π s t a s' t' h
  have h' : Executes π ((body s).run s) t (a,s') t' := h
  obtain ⟨sub,h₁,replayed⟩ := ok s π s t a s' t' h'
  refine ⟨sub,h₁,fun valid ↦ ?_⟩
  change Executes π ((body (native s)).run (native s)) _ _ _
  rw [same]
  exact replayed valid

private theorem finish (s : Standalone.Layout) (f : Frontier) (tau q : LocalPoint) (low : Nat)
    (ends : List (LocalPoint × E)) (kappa : E) (mu : List E) :
    Replays (finishGates s f tau q low ends kappa mu) := by
  let body := fun st : RoundState ↦
    let an := st.rows.take s.key.outputBits
    let slot := st.rows.take (s.key.slotBits-1)
    let bitEq := eqEval q.a an * eqEval (q.y.drop low) st.high * eqEval q.z st.components
    (liftM (finishRows s f tau st an slot ends bitEq kappa mu) : Checks GateResult)
  have final : Replays (get >>= body) := inspect body (fun _ ↦ rfl) (fun _ ↦ liftAny _)
  unfold finishGates
  exact inspect (fun st ↦ flush st.pending >>= fun _ ↦ get >>= body) (fun _ ↦ rfl) fun st ↦
    (flushReplays st.pending).bind fun _ _ ↦ final

private theorem installTargets (target : List E) (pending : List Coordinate) :
    Replays (modify (m := Checks) fun s ↦ {s with target, pending}) := by
  intro π s t a s' t' h
  obtain ⟨e,rfl⟩ := executes_pure.mp h
  cases e
  exact ⟨fun _ h ↦ h,trivial,fun _ ↦ rfl⟩

private theorem warm (n : Nat) : Replays (forIn (List.range n) PUnit.unit fun _ _ ↦ do
      let _ ← commonRound none
      return .yield PUnit.unit) := by
  have loop (xs : List Nat) : Replays (forIn xs PUnit.unit fun _ _ ↦ do
      let _ ← commonRound none
      return .yield PUnit.unit) := by
    induction xs with
    | nil => exact Replays.pure _ trivial
    | cons _ xs ih => simp only [List.forIn_cons,bind_assoc,pure_bind]; exact (common none).bind fun _ _ ↦ ih
  exact loop _

theorem gates (s : Standalone.Layout) (pre : Option Prefix) (shape : ∀ p, pre=some p → p.claim.output.length=11) :
    Replays (Standalone.gates s pre) := by
  unfold Standalone.gates
  refine (liftAny _).bind fun tau _ ↦ (liftAny _).bind fun q _ ↦ ?_
  let a := s.key.outputBits
  let y := s.header.instanceBits.toNat
  let q := LocalPoint.split q a y
  cases mode : s.key.rmfe with
  | true =>
    simp only [ite_true,Bool.not_true,Bool.false_eq_true,ite_false]
    refine (liftAny (packedStart q)).bind fun ⟨start,mu,kappa⟩ _ ↦
      (liftAny (frontier s)).bind fun f _ ↦ (installTargets _ _).bind fun _ _ ↦ ?_
    cases pre with
    | none => simp only [pure_bind]; exact finish s f _ _ _ _ _ _
    | some p => exact (base s p (shape p rfl)).bind fun ends _ ↦ finish s f _ _ _ ends kappa mu
  | false =>
    simp only [Bool.false_eq_true,ite_false,pure_bind,Bool.not_false,ite_true]
    refine (liftAny (frontier s)).bind fun f _ ↦ (installTargets _ _).bind fun _ _ ↦ ?_
    cases pre with
    | none => simp only [pure_bind]; exact finish s f _ _ _ _ _ _
    | some p => exact (warm _).bind fun _ _ ↦ (base s p (shape p rfl)).bind fun ends _ ↦ finish s f _ _ _ ends _ _

end RCSModel.Soundness.KeccakReplay
end
