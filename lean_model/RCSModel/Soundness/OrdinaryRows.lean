module

public import RCSModel.Soundness.GateTailSpec

/-! On the ordinary branch the terminal Boolean ABC relation is checked at the
same instance point as the native ABC and bus product. -/
@[expose] public section
namespace RCSModel.Soundness.GateTail

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.Params
open RCSModel.Standalone RCSModel.Soundness.ChannelBatch RCSModel.Soundness.BusSlot
open RCSModel.Soundness.MatrixAction RCSModel.Soundness.Opening

def booleanValue (s : Standalone.Layout) (w : Nat → UInt64) (g : GateResult) (eq k : E) : E :=
  let h := channelValue s w g
  eq*(h 3*h 4+k*h 5)

def wrongRows (s : Standalone.Layout) (w : Nat → UInt64) (g : GateResult) (f : Frontier)
    (values : List E) (nativeEq bitEq k : E) : Prop :=
  values.getD 0 0 ≠ nativeValue s w g nativeEq ∨ values.getD 1 0 ≠ booleanValue s w g bitEq k ∨
    values.getD 2 0 ≠ busValue s w f g ∨ ∃ i, endpointError s w g.endpoints i ≠ 0

theorem checkedBoolean {s : Standalone.Layout} (w : Nat → UInt64) (g : GateResult)
    (f : Frontier) (values : List E) (neq beq k : E) (bit : List E)
    (wrong : wrongRows s w g f values neq beq k)
    (abc : ∃ a b c, bit=[a,b,c] ∧ values.getD 1 0=beq*(a*b+k*c)) :
    wrongTail s w f g (values.getD 0 0) neq (values.getD 2 0) bit none := by
  rcases wrong with native | boolean | bus | endpoint
  · exact Or.inl native
  · refine Or.inr (Or.inl fun fit ↦ boolean ?_)
    obtain ⟨a,b,c,rfl,read⟩ := abc
    obtain ⟨(ha : a = _),(hb : b = _),(hc : c = _)⟩ := fit
    simpa only [booleanValue,ha,hb,hc] using read
  · exact Or.inr (Or.inr (Or.inl bus))
  · exact Or.inr (Or.inr (Or.inr endpoint))

noncomputable def ordinaryRowsOpeningSpec {s : Standalone.Layout} (valid : s.valid = true)
    (keyOk : s.key.admissible = true) (ordinary : s.key.rmfe = false) (W : Word) (f : Frontier)
    (tau : LocalPoint) (st : RoundState) (an slot : List E) (endpoints : List (LocalPoint × E))
    (bitEq kappa : E) (mu : List E) (ood : StackClaim)
    (unique : (answering s.stack s.statement.logInvRate.toNat W ood).Subsingleton)
    (multi : IsMultiaffine s.stack ood.1) :
    let g : GateResult := ⟨0,st.high,st.components,⟨an,an,slot,f.gamma,[]⟩,endpoints⟩
    let neq := eqEval tau.a an * eqEval tau.y st.high * eqEval tau.z st.components
    Spec (finishRows s f tau st an slot endpoints bitEq kappa mu >>= fun out ↦ openGateWitness s out ood)
      (fun h ↦ rootShape s.stack s.statement.logInvRate.toNat W h ∧
        ∀ q ∈ answering s.stack s.statement.logInvRate.toNat W ood,
          wrongRows s (candidateWords q) g f st.target neq bitEq kappa)
      (fun tensor _ ↦ s.key.freshValue tensor ≠ tensor.value) εmsg 0 0 := by
  intro g neq
  let P := fun h ↦ rootShape s.stack s.statement.logInvRate.toNat W h ∧
    ∀ q ∈ answering s.stack s.statement.logInvRate.toNat W ood,
      wrongRows s (candidateWords q) g f st.target neq bitEq kappa
  have stable : ∀ h x, P h → P (h++[Ev.read x]) := fun _ x hp ↦ ⟨rootShape_read hp.1 x,hp.2⟩
  simp only [finishRows,ordinary,Bool.false_eq_true,↓reduceIte,
    VerifierProgram.bind_eq,VerifierProgram.bind_assoc]
  refine (abcSpec P stable (st.target.getD 1 0) bitEq kappa).bind' fun bit ↦ ?_
  apply (gateTailOpeningSpec valid keyOk W f g _ neq _ bit none (by simp) ood unique multi).mono
  · exact fun _ hp ↦ ⟨hp.1.1,fun q hq ↦ checkedBoolean _ g f st.target neq bitEq kappa bit (hp.1.2 q hq) hp.2⟩
  · exact fun _ _ h ↦ h
  all_goals exact le_rfl

end RCSModel.Soundness.GateTail
end
