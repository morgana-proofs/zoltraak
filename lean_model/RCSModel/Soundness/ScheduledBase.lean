module

public import RCSModel.Soundness.ScheduledDrain
public import RCSModel.Soundness.KeccakBase
public import RCSModel.Soundness.KeccakPrefixDispatch

/-! The Keccak base uses the same candidate and the same ordinary slot family
as the terminal witness opening. In ordinary mode up to four real instance
coordinates are consumed before the Keccak pack and wire loops. -/
@[expose] public section
namespace RCSModel.Soundness.ScheduledChannels

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.Params LeanVM.Protocol.KeccakGkr
open RCSModel.Standalone RCSModel.Accumulator RCSModel.Soundness.Opening
open GateTail LowRounds ScheduleHistory KeccakCoupled KeccakOutput
open scoped ENNReal

def baseReads (s : Standalone.Layout) (pre : Option Prefix) : Checks (List (LocalPoint × E)) :=
  match pre with
  | none => pure []
  | some p => do
    if !s.key.rmfe then
      for _ in List.range (min s.header.instanceBits.toNat 4) do
        let _ ← commonRound none
    base s p

def warm (s : Standalone.Layout) := if s.key.rmfe then 0 else min s.header.instanceBits.toNat 4

def ticks {α : Type} (xs : List α) : Checks PUnit :=
  forIn xs PUnit.unit fun _ _ ↦ do
    let _ ← commonRound none
    return .yield PUnit.unit

theorem ticks_eq {α : Type} (items : List α) (cs : List Coordinate) (h : items.length=cs.length) :
    ticks items = flush cs := by
  induction items generalizing cs with
  | nil => cases cs <;> first | rfl | simp at h
  | cons _ items ih =>
    cases cs with
    | nil => simp at h
    | cons c tail =>
      simp only [ticks,flush,List.forIn_cons,bind_assoc,pure_bind]
      exact congrArg (fun body : Checks PUnit ↦ commonRound none >>= fun _ ↦ body) (ih tail (Nat.succ.inj h))

theorem base_run (s : Standalone.Layout) (p : Prefix) (st : RoundState) (fits : warm s ≤ st.pending.length) :
    (baseReads s (some p)).run st = ((flush (st.pending.take (warm s))).run st >>= fun r ↦ (base s p).run r.2) := by
  cases mode : s.key.rmfe with
  | true => simp [baseReads,warm,mode,flush,StateT.run_bind]
  | false =>
    let n := min s.header.instanceBits.toNat 4
    have bound : n≤st.pending.length := by simpa only [warm,mode,Bool.false_eq_true,ite_false,n] using fits
    have len : (List.range n).length=(st.pending.take n).length := by
      rw [List.length_range,List.length_take,Nat.min_eq_left bound]
    have same := congrArg (fun body : Checks PUnit ↦ body >>= fun _ ↦ base s p) (ticks_eq (List.range n) _ len)
    simpa only [baseReads,warm,mode,Bool.not_false,Bool.false_eq_true,ite_true,ite_false,ticks,n,
      StateT.run_bind] using congrArg (fun v : Checks (List (LocalPoint × E)) ↦ v.run st) same

theorem warm_fits (s : Standalone.Layout) :
    warm s ≤ (schedule s (lowBits s)).length := by
  cases mode : s.key.rmfe <;> simp [warm,lowBits,schedule,mode] <;> omega

noncomputable def baseSpec {s : Standalone.Layout} (valid : s.valid=true) (key : s.key.admissible=true)
    (W : Word) (ood : StackClaim) (unique : (answering s.stack s.statement.logInvRate.toNat W ood).Subsingleton)
    (f : Frontier) (tau q : LocalPoint) (mu : List E) (kappa : E) (pre : Option Prefix) (ready : KeccakOutput.Ready s pre)
    (st : RoundState) (aligned : Aligned (schedule s (lowBits s)) st) (fits : warm s≤st.pending.length)
    (native : st.advice=none) :
    let S := answering s.stack s.statement.logInvRate.toNat W ood
    let O := slots s tau q f mu kappa
    Spec ((baseReads s pre).run st)
      (Doomed (fun _ ↦ S) (fun v ↦ O.holds st v ∧ KeccakOutput.claims s (candidateWords v) pre))
      (fun out h ↦ O.reachable out.2 ∧ out.2.advice=none ∧
        Doomed (fun _ ↦ S) (fun v ↦ O.holds out.2 v ∧ KeccakInput.EndpointsFit s (candidateWords v) out.1) h)
      εmsg 0 0 := by
  intro S O
  cases pre with
  | none =>
    refine (Spec.ret ([],st)).mono (fun _ bad ↦ ?_) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
    exact ⟨aligned,native,bad.mono fun _ z ↦ ⟨z.1,trivial⟩⟩
  | some p =>
    let cmp := ready.choose
    let n := ready.choose_spec.choose
    have act : Active s p.id cmp n := ready.choose_spec.choose_spec.1
    have count := ready.choose_spec.choose_spec.2.1
    have shape := ready.choose_spec.choose_spec.2.2
    have stable : Stable (fun _ : List Ev ↦ S) := fun _ _ _ ↦ rfl
    have size : ∀ _ : List Ev, S.ncard ≤ 1 := fun _ ↦ Set.ncard_le_one_iff_subsingleton.mpr unique
    have e3 : ((1:Nat):ENNReal)*errE 3 ≤ εmsg := by simpa only [Nat.cast_one,one_mul] using three_fits
    have e2 : ((1:Nat):ENNReal)*errE 2 ≤ εmsg := by
      simpa only [Nat.cast_one,one_mul,pow_zero,errE,div_eq_mul_inv] using EndToEnd.Sound.discount_le 0 2 (by decide)
    have prod : (2:ENNReal)⁻¹ ^ grindingBits (productBits-1) * (((1:Nat):ENNReal)*errE 46) ≤ εmsg := by
      rw [Nat.cast_one,one_mul,grindingBits_product]
      simpa only [errE,div_eq_mul_inv] using EndToEnd.Sound.discount_le 3 46 (by decide)
    rw [base_run s p st fits]
    let head := st.pending.take (warm s)
    let tail := st.pending.drop (warm s)
    let carry := fun v : Column s.stack ↦ prefixClaims s (candidateWords v) p
    have flush := flushWhenSpec stable size O (fun _ ↦ True)
      (fun _ ok _ _ hp _ ↦ live_head ok hp) carry e3 head tail st aligned (List.take_append_drop ..).symm
      (fun _ _ ↦ trivial)
    refine flush.bind' fun res ↦ ?_
    by_cases ok : O.reachable res.2 ∧ res.2.advice=none
    · apply (KeccakInput.specification stable size O (flushActive _ _ _) (recordStable _ _) (fun _ ↦ True)
        valid key candidateWords p act count shape res.2 ok.1 ok.2 prod e3 e2 zero_le).mono
      · exact fun _ h ↦ h.2.2.mono fun _ z ↦ ⟨z.1,z.2.1⟩
      · exact fun _ _ h ↦ ⟨h.1,h.2.1,h.2.2.mono fun _ z ↦ ⟨z.1,z.2,trivial⟩⟩
      all_goals exact le_rfl
    · exact Compile.Spec.dead.mono (fun _ h ↦ ok ⟨h.1.reachable,h.1.advice.trans native⟩)
        (fun _ _ h ↦ h) le_rfl zero_le le_rfl

end RCSModel.Soundness.ScheduledChannels
end
