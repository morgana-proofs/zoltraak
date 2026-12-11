module

public import RCSModel.Soundness.ScheduledOpening
public import RCSModel.Soundness.KeccakCoupledBase

/-! The actual remainder of the gate verifier discharges all pending ordinary
coordinates, including rows after the Keccak base, then opens the real tensor. -/
@[expose] public section
namespace RCSModel.Soundness.ScheduledChannels

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.Params
open RCSModel.Standalone RCSModel.Accumulator RCSModel.Soundness.Opening
open GateTail LowRounds ScheduleHistory KeccakCoupled
open scoped ENNReal

theorem records_projection {plan st h} (r : Records plan st h) (c : ChiClaim) (p : List E) (v : E) :
    Records plan (KeccakProjection.record c p v st) h := by
  cases b : c.beta <;> simp only [KeccakProjection.record,b] <;>
    exact ⟨r.schedule,r.high,r.components,r.rows,r.targets⟩

theorem recordStable {β : Type} (plan : List Coordinate) (F : β → Family) :
    RecordStable (ordinarySlots plan F) := by
  intro st aligned c p v
  obtain ⟨h,r⟩ := aligned
  have recorded := records_projection r c p v
  refine ⟨⟨h,recorded⟩,?_⟩
  intro q fits k
  have hk := fits k
  change _ = value _ st (history plan st) k
  change _ = value _ (KeccakProjection.record c p v st) (history plan _) k at hk
  rw [history_eq r]
  rw [history_eq recorded] at hk
  cases b : c.beta <;> simpa only [KeccakProjection.record,b,value] using hk

theorem finish_run (s : Standalone.Layout) (f : Frontier) (tau q : LocalPoint) (ends : List (LocalPoint × E))
    (kappa : E) (mu : List E) (st : RoundState) (ood : StackClaim) :
    ((finishGates s f tau q (lowBits s) ends kappa mu).run st >>= fun res ↦ openGateWitness s res.1 ood) =
      ((flush st.pending).run st >>= fun res ↦
        finishRows s f tau res.2 (res.2.rows.take s.key.outputBits) (res.2.rows.take (s.key.slotBits-1))
          ends (bitWeight s q res.2) kappa mu >>= fun g ↦ openGateWitness s g ood) := by
  simp only [finishGates,flush,bitWeight,StateT.run_bind,StateT.run_get,StateT.run_liftM,
    bind_assoc,pure_bind]

noncomputable def finishSpec {s : Standalone.Layout} (valid : s.valid=true) (key : s.key.admissible=true)
    (W : Word) (f : Frontier) (tau q : LocalPoint) (st : RoundState)
    (aligned : Aligned (schedule s (lowBits s)) st) (ends : List (LocalPoint × E)) (kappa : E) (mu : List E)
    (table : s.key.rmfe=true → mu.length=16) (ood : StackClaim)
    (unique : (answering s.stack s.statement.logInvRate.toNat W ood).Subsingleton)
    (multi : IsMultiaffine s.stack ood.1) :
    Spec ((finishGates s f tau q (lowBits s) ends kappa mu).run st >>= fun res ↦ openGateWitness s res.1 ood)
      (fun h ↦ rootShape s.stack s.statement.logInvRate.toNat W h ∧
        ∀ v ∈ answering s.stack s.statement.logInvRate.toNat W ood,
          ¬((slots s tau q f mu kappa).holds st v ∧ ∀ i, endpointError s (candidateWords v) ends i=0))
      (fun tensor _ ↦ s.key.freshValue tensor ≠ tensor.value) εmsg 0 0 := by
  let S := answering s.stack s.statement.logInvRate.toNat W ood
  let O := slots s tau q f mu kappa
  let carry := fun v : Column s.stack ↦ ∀ i, endpointError s (candidateWords v) ends i=0
  have step := flushWhenSpec (ε := εmsg) (L := 1) (C := fun _ ↦ S) (fun _ _ _ ↦ rfl)
    (fun _ ↦ Set.ncard_le_one_iff_subsingleton.mpr unique) O (fun _ ↦ True)
    (fun _ ok _ _ hp _ ↦ live_head ok hp) carry
    (by simpa only [Nat.cast_one,one_mul] using three_fits) st.pending [] st aligned
    (List.append_nil _).symm (fun _ _ ↦ trivial)
  let root := rootShape s.stack s.statement.logInvRate.toNat W
  have saved := EndToEnd.Sound.Spec.frame step root (keep_commits (movesFlush st.pending st)
    (fun cs ↦ ShapeOK₀ s.stack s.statement.logInvRate.toNat cs ∧ wordOf cs 0=W))
  rw [finish_run]
  refine (saved.mono (fun _ h ↦ ⟨h.2,h.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun res ↦ ?_
  by_cases ready : Aligned (schedule s (lowBits s)) res.2 ∧ res.2.pending=[]
  · exact (terminalSpec valid key W f tau q res.2 ready.1 ready.2 ends kappa mu table ood unique multi).mono
      (fun _ h ↦ ⟨h.2,h.1.2.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · exact Compile.Spec.dead.mono (fun _ h ↦ ready ⟨h.1.1.reachable,h.1.2.1⟩)
      (fun _ _ h ↦ h) le_rfl zero_le le_rfl

end RCSModel.Soundness.ScheduledChannels
end
