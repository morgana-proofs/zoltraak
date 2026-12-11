module

public import RCSModel.Soundness.ScheduledBase
public import RCSModel.Soundness.ScheduledStart
public import RCSModel.Soundness.KeccakMoves

/-! From the two product roots' frontier onward, ordinary and exceptional
claims run on the same candidate commitment, all the way to the tensor. -/
@[expose] public section
namespace RCSModel.Soundness.ScheduledChannels

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.Params
open RCSModel.Standalone RCSModel.Accumulator RCSModel.Soundness.Opening
open GateTail LowRounds ScheduleHistory KeccakCoupled
open scoped ENNReal

def initialized (s : Standalone.Layout) (st : RoundState) (start bus : E) : RoundState :=
  {st with pending := schedule s (lowBits s), target := [0,start,bus]}

def fromFrontier (s : Standalone.Layout) (f : Frontier) (tau q : LocalPoint) (pre : Option Prefix)
    (st : RoundState) (start kappa : E) (mu : List E) (ood : StackClaim) : VP TensorClaim := do
  let (ends,st) ← (baseReads s pre).run (initialized s st start f.value)
  let (g,_) ← (finishGates s f tau q (lowBits s) ends kappa mu).run st
  openGateWitness s g ood

theorem baseReadMoves (s : Standalone.Layout) (pre : Option Prefix) (st : RoundState)
    (fits : warm s ≤ st.pending.length) : KeccakMoves.Allowed ((baseReads s pre).run st) := by
  cases pre with
  | none => exact Moves.pure trivial
  | some p =>
    rw [base_run s p st fits]
    have src := KeccakMoves.flushMoves (st.pending.take (warm s)) st
    have dst : ∀ x : PUnit × RoundState, KeccakMoves.Allowed ((Standalone.base s p).run x.2) := by
      intro x
      with_reducible exact @KeccakMoves.base s p x.2
    unfold KeccakMoves.Allowed at src dst ⊢
    with_reducible exact Moves.seq' (f := fun x : PUnit × RoundState ↦ (Standalone.base s p).run x.2) src (fun x _ ↦ dst x)

noncomputable def frontierSpec {s : Standalone.Layout} (valid : s.valid=true) (key : s.key.admissible=true)
    (W : Word) (f : Frontier) (tau q : LocalPoint) (pre : Option Prefix) (ready : KeccakOutput.Ready s pre)
    (st : RoundState) (freshY : st.high=[]) (freshZ : st.components=[]) (freshR : st.rows=[])
    (native : st.advice=none) (start kappa : E) (mu : List E) (table : s.key.rmfe=true → mu.length=16)
    (ood : StackClaim) (unique : (answering s.stack s.statement.logInvRate.toNat W ood).Subsingleton)
    (multi : IsMultiaffine s.stack ood.1) :
    Spec (fromFrontier s f tau q pre st start kappa mu ood)
      (fun h ↦ rootShape s.stack s.statement.logInvRate.toNat W h ∧
        ∀ v ∈ answering s.stack s.statement.logInvRate.toNat W ood,
          ¬((∀ k, entry ⟨0,start,f.value⟩ k = (family s (candidateWords v) tau q f mu kappa).sum
            (highBits s+s.key.componentBits+rowLimit s.key.outputBits (s.key.slotBits-1) k) [] k) ∧
            KeccakOutput.claims s (candidateWords v) pre))
      (fun tensor _ ↦ s.key.freshValue tensor ≠ tensor.value) εmsg 0 0 := by
  let init := initialized s st start f.value
  have ok : Aligned (schedule s (lowBits s)) init :=
    ⟨[],rfl,freshY.symm,freshZ.symm,freshR.symm,rfl⟩
  have fit : warm s ≤ init.pending.length := warm_fits s
  let root := rootShape s.stack s.statement.logInvRate.toNat W
  have moves := baseReadMoves s pre init fit
  have run := EndToEnd.Sound.Spec.frame
    (baseSpec valid key W ood unique f tau q mu kappa pre ready init ok fit native)
    root (keep_commits moves (fun cs ↦ ShapeOK₀ s.stack s.statement.logInvRate.toNat cs ∧ wordOf cs 0=W))
  unfold fromFrontier
  refine (run.mono (fun _ h ↦ ⟨?_,h.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun out ↦ ?_
  · intro v mem hv
    exact h.2 v mem ⟨(initial_holds s _ st freshY freshZ freshR 0 start f.value v).mp hv.1,hv.2⟩
  · by_cases reachable : Aligned (schedule s (lowBits s)) out.2
    · exact (finishSpec valid key W f tau q out.2 reachable out.1 kappa mu table ood unique multi).mono
        (fun _ h ↦ ⟨h.2,h.1.2.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    · exact Compile.Spec.dead.mono (fun _ h ↦ reachable h.1.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

end RCSModel.Soundness.ScheduledChannels
end
