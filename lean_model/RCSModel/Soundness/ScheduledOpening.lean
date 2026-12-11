module

public import RCSModel.Soundness.ScheduledTerminal
public import RCSModel.Soundness.RmfeRows
public import RCSModel.Standalone.Execution
public import RCSModel.Soundness.KeccakMoves

/-! From the last shared rounds through the same dense witness opening. The
candidate is fixed by the early commitment and its out-of-domain response. -/
@[expose] public section
namespace RCSModel.Soundness.ScheduledChannels

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.Params
open RCSModel.Standalone RCSModel.Accumulator RCSModel.Soundness.Opening
open GateTail LowRounds ScheduleHistory KeccakCoupled
open scoped ENNReal

def bitWeight (s : Standalone.Layout) (q : LocalPoint) (st : RoundState) : E :=
  eqEval q.a (st.rows.take s.key.outputBits) * eqEval (q.y.drop (lowBits s)) st.high * eqEval q.z st.components

noncomputable def slots (s : Standalone.Layout) (tau q : LocalPoint) (f : Frontier) (mu : List E) (kappa : E) :
    OrdinarySlots (Column s.stack) :=
  ordinarySlots (schedule s (lowBits s)) (fun v ↦ family s (candidateWords v) tau q f mu kappa)

theorem holds_at_end {s : Standalone.Layout} {st} (aligned : Aligned (schedule s (lowBits s)) st)
    (done_ : st.pending=[]) (v : Column s.stack) (tau q : LocalPoint) (f : Frontier)
    (mu : List E) (kappa : E) (ends : List (LocalPoint × E)) :
    (slots s tau q f mu kappa).holds st v ↔ ∀ k, st.target.getD (number k) 0 =
      targets s (candidateWords v) tau q f mu kappa (terminalGate st s f ends) k := by
  obtain ⟨h,record⟩ := aligned
  change (∀ k, _ = value _ st (history (schedule s (lowBits s)) st) k) ↔ _
  simp only [history_eq record,terminal_value record done_ _ tau q f mu kappa ends]

theorem native_target (s : Standalone.Layout) (w : Nat → UInt64) (tau q : LocalPoint) (f : Frontier)
    (mu : List E) (kappa : E) (g : GateResult) (rmfe : s.key.rmfe=true) :
    targets s w tau q f mu kappa g .native = (operands s w g tau f mu 0 0 0).sum 4 [] .native := by
  simp only [targets,lowBits,rmfe,ite_true,Family.sum,List.nil_append]
  rfl

theorem bus_target (s : Standalone.Layout) (w : Nat → UInt64) (tau q : LocalPoint) (f : Frontier)
    (mu : List E) (kappa : E) (g : GateResult) (rmfe : s.key.rmfe=true) :
    targets s w tau q f mu kappa g .bus = (operands s w g tau f mu 0 0 0).sum 4 [] .bus := by
  simp only [targets,lowBits,rmfe,ite_true,Family.sum,List.nil_append]
  rfl

theorem movesFlush (cs : List Coordinate) (st : RoundState) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) ((flush cs).run st) :=
  KeccakMoves.flushMoves cs st

noncomputable def terminalSpec {s : Standalone.Layout} (valid : s.valid=true) (key : s.key.admissible=true)
    (W : Word) (f : Frontier) (tau q : LocalPoint) (st : RoundState) (aligned : Aligned (schedule s (lowBits s)) st)
    (done_ : st.pending=[]) (ends : List (LocalPoint × E)) (kappa : E) (mu : List E)
    (table : s.key.rmfe=true → mu.length=16) (ood : StackClaim)
    (unique : (answering s.stack s.statement.logInvRate.toNat W ood).Subsingleton)
    (multi : IsMultiaffine s.stack ood.1) :
    Spec (finishRows s f tau st (st.rows.take s.key.outputBits) (st.rows.take (s.key.slotBits-1)) ends
      (bitWeight s q st) kappa mu >>= fun out ↦ openGateWitness s out ood)
      (fun h ↦ rootShape s.stack s.statement.logInvRate.toNat W h ∧
        ∀ v ∈ answering s.stack s.statement.logInvRate.toNat W ood,
          ¬((slots s tau q f mu kappa).holds st v ∧ ∀ i, endpointError s (candidateWords v) ends i=0))
      (fun tensor _ ↦ s.key.freshValue tensor ≠ tensor.value) εmsg 0 0 := by
  let g := terminalGate st s f ends
  cases mode : s.key.rmfe with
  | false =>
    apply (ordinaryRowsOpeningSpec valid key mode W f tau st _ _ ends (bitWeight s q st) kappa mu ood unique multi).mono
      (hε := le_rfl) (hL := le_rfl) (hT := le_rfl)
    · rintro hist ⟨root,bad⟩
      refine ⟨root,fun v hv ↦ ?_⟩
      by_contra fits
      simp only [wrongRows,not_or,not_not,not_exists] at fits
      apply bad v hv
      refine ⟨(holds_at_end aligned done_ v tau q f mu kappa ends).mpr (fun k ↦ ?_),fits.2.2.2⟩
      cases k with
      | native => simpa [number,targets,lowBits,mode,Cube.sum,weight,terminalGate,rows] using fits.1
      | boolean => simpa [number,targets,operand,mode,booleanValue,weight,bitWeight,terminalGate,rows] using fits.2.1
      | bus => simpa [number,targets,lowBits,mode,Cube.sum,terminalGate,rows] using fits.2.2.1
    · exact fun _ _ h ↦ h
  | true =>
    apply (rmfeRowsOpeningSpec valid key mode W f tau st _ _ ends (bitWeight s q st) kappa mu (table mode)
      ood unique multi).mono (hε := le_rfl) (hL := le_rfl) (hT := le_rfl)
    · rintro hist ⟨root,bad⟩
      refine ⟨root,fun v hv ↦ ?_⟩
      by_contra fits
      simp only [wrongStart,not_or,not_not,otherFit] at fits
      apply bad v hv
      refine ⟨(holds_at_end aligned done_ v tau q f mu kappa ends).mpr (fun k ↦ ?_),fits.1.2.2⟩
      cases k with
      | native => exact fits.1.1.trans (native_target _ _ _ _ _ _ _ _ mode).symm
      | boolean => simpa [number,targets,operand,mode,weight,bitWeight,terminalGate,rows] using fits.2
      | bus => exact fits.1.2.1.trans (bus_target _ _ _ _ _ _ _ _ mode).symm
    · exact fun _ _ h ↦ h

end RCSModel.Soundness.ScheduledChannels
end
