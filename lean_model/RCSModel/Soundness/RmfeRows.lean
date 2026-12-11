module

public import RCSModel.Soundness.LowBatch

/-! Complete RMFE terminal reduction. The Boolean ABC read is followed by one
random combination of its three operands, the four low-coordinate rounds, and
the same committed-witness opening used by the ordinary branch. -/
@[expose] public section
namespace RCSModel.Soundness.LowRounds

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.Params
open RCSModel.Standalone RCSModel.Accumulator RCSModel.Soundness.GateTail RCSModel.Soundness.Opening
open OracleComp
open scoped ENNReal

noncomputable def scaleSpec {s : Standalone.Layout} (S : Set (Column s.stack)) (unique : S.Subsingleton)
    (g : GateResult) (tau : LocalPoint) (f : Frontier) (mu : List E) (n b p eq k x y z : E)
    (abc : b = eq*(x*y+k*z)) :
    Spec (VerifierProgram.sampleChallenges 3)
      (fun _ ↦ ∀ q ∈ S, wrongStart s (candidateWords q) g tau f mu n b p eq k)
      (fun xs _ ↦ xs.length=3 ∧ ∀ q ∈ S, ¬checkedStart s (candidateWords q) g tau f mu n p [x,y,z] xs)
      εmsg (1/(Fintype.card E : ℝ≥0∞)) 0 := by
  classical
  let pre := ∀ q ∈ S, wrongStart s (candidateWords q) g tau f mu n b p eq k
  let post := fun xs : List E ↦ xs.length=3 ∧ ∀ q ∈ S, ¬checkedStart s (candidateWords q) g tau f mu n p [x,y,z] xs
  have small : 1/(Fintype.card E : ℝ≥0∞) < 1 := by
    simpa using EndToEnd.Sound.div_card_lt_one (N := 1) (by decide)
  have bound h (bad : pre) :
      VerifierProgram.escRet (fun xs _ ↦ post xs) h [] (RomSpec.samplesFrom 3 []) ≤
        1/(Fintype.card E : ℝ≥0∞) := by
    rw [RomSpec.escRet_samplesFrom]
    by_cases live : S.Nonempty
    · let q := live.choose
      have hq : q ∈ S := live.choose_spec
      refine (prEvent_mono _ _ (fun xs ↦ checkedStart s (candidateWords q) g tau f mu n p [x,y,z] (List.ofFn xs))
        fun xs failed ↦ ?_).trans (scale_escape s (candidateWords q) g tau f mu n b p eq k x y z (bad q hq) abc)
      by_contra no
      exact failed ⟨by simp,fun r hr ↦ (unique hq hr) ▸ no⟩
    · have yes (xs : Fin 3 → E) : post ([]++List.ofFn xs) :=
        ⟨by simp,fun q hq ↦ (live ⟨q,hq⟩).elim⟩
      simp only [yes,not_true_eq_false,prEvent_false]; exact zero_le
  have sampled := Spec.ofNoMove (εmax := εmsg) (T := 0)
    (fun {_ _ next} _ after ↦ (RomSpec.samplesFrom_only 3 []).noMove _ next after) small bound
  have same : RomSpec.samplesFrom 3 [] = VerifierProgram.sampleChallenges 3 := by
    rw [RomSpec.samplesFrom_eq]
    simp only [List.nil_append]
    exact VerifierProgram.bind_ret _
  exact (sampled.congr same).mono (fun _ h ↦ h) (fun _ _ h ↦ h) le_rfl (by simp) le_rfl

noncomputable def rmfeRowsOpeningSpec {s : Standalone.Layout} (valid : s.valid = true)
    (keyOk : s.key.admissible = true) (rmfe : s.key.rmfe = true) (W : Word) (f : Frontier)
    (tau : LocalPoint) (st : RoundState) (an slot : List E) (endpoints : List (LocalPoint × E))
    (bitEq kappa : E) (mu : List E) (table : mu.length=16) (ood : StackClaim)
    (unique : (answering s.stack s.statement.logInvRate.toNat W ood).Subsingleton)
    (multi : IsMultiaffine s.stack ood.1) :
    let g : GateResult := ⟨0,st.high,st.components,⟨an,an,slot,f.gamma,[]⟩,endpoints⟩
    Spec (finishRows s f tau st an slot endpoints bitEq kappa mu >>= fun out ↦ openGateWitness s out ood)
      (fun h ↦ rootShape s.stack s.statement.logInvRate.toNat W h ∧
        ∀ q ∈ answering s.stack s.statement.logInvRate.toNat W ood,
          wrongStart s (candidateWords q) g tau f mu (st.target.getD 0 0) (st.target.getD 1 0)
            (st.target.getD 2 0) bitEq kappa)
      (fun tensor _ ↦ s.key.freshValue tensor ≠ tensor.value) εmsg 0 0 := by
  intro g
  let rate := s.statement.logInvRate.toNat
  let S := answering s.stack rate W ood
  let root := rootShape s.stack rate W
  let n := st.target.getD 0 0
  let b := st.target.getD 1 0
  let p := st.target.getD 2 0
  let P := fun h ↦ root h ∧ ∀ q ∈ S, wrongStart s (candidateWords q) g tau f mu n b p bitEq kappa
  let cost := 1/(Fintype.card E : ℝ≥0∞)
  have budget : cost ≤ εmsg := by
    simpa only [cost,pow_zero,one_mul,Nat.cast_one] using EndToEnd.Sound.discount_le 0 1 (by decide)
  have stable : ∀ h x, P h → P (h++[Ev.read x]) := fun _ x ok ↦ ⟨rootShape_read ok.1 x,ok.2⟩
  simp only [finishRows,rmfe,ite_true,VerifierProgram.bind_eq,VerifierProgram.bind_assoc]
  refine (abcSpec P stable b bitEq kappa cost budget).bind' fun bit ↦ ?_
  by_cases checked : ∃ x y z, bit=[x,y,z] ∧ b=bitEq*(x*y+kappa*z)
  · let x := bit.getD 0 0
    let y := bit.getD 1 0
    let z := bit.getD 2 0
    have shaped : bit = [x,y,z] ∧ b=bitEq*(x*y+kappa*z) := by
      obtain ⟨u,v,t,rfl,h⟩ := checked
      exact ⟨rfl,h⟩
    have accepted := shaped.2
    have sc := scaleSpec S unique g tau f mu n b p bitEq kappa x y z accepted
    rw [← shaped.1] at sc
    have saved := EndToEnd.Sound.Spec.frame sc root
      (keep_commits (Moves.sampleN 3) (fun cs ↦ ShapeOK₀ s.stack rate cs ∧ wordOf cs 0 = W))
    refine (saved.mono (fun _ h ↦ ⟨h.1.2,h.1.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' fun xs ↦ ?_
    by_cases len : xs.length=3
    · have repr : [xs.getD 0 0,xs.getD 1 0,xs.getD 2 0] = xs :=
        (ofFn_three (fun i ↦ xs.getD i.val 0)).symm.trans (samples_of_length xs 3 len)
      have next := openingSpec valid keyOk W f g tau bit mu table (xs.getD 0 0) (xs.getD 1 0)
        (xs.getD 2 0) ⟨n,dot xs bit,p⟩ ood unique multi
      refine (next.mono (fun _ h ↦ ⟨h.2,h.1.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).congr ?_
      unfold suffix
      simp only [VerifierProgram.bind_eq,repr]
      rfl
    · exact Compile.Spec.dead.mono (fun _ h ↦ len h.1.1) (fun _ _ h ↦ h) le_rfl zero_le le_rfl
  · exact Compile.Spec.dead.mono (fun _ h ↦ checked h.2) (fun _ _ h ↦ h) le_rfl zero_le le_rfl

end RCSModel.Soundness.LowRounds
end
