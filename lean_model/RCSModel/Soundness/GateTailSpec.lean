module

public import RCSModel.Soundness.BusOpening

/-! End of the common gate and permutation reduction, after the Boolean triple or its
RMFE low-coordinate compression has been read. Both paths now enter the same native ABC
and two-sided product check, before their final random linear combinations. -/
@[expose] public section
namespace RCSModel.Soundness.GateTail

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.Params
open RCSModel.Standalone RCSModel.Soundness.ChannelBatch RCSModel.Soundness.BusSlot
open RCSModel.Soundness.MatrixAction RCSModel.Soundness.Opening
open scoped ENNReal

def nativeValue (s : Standalone.Layout) (w : Nat → UInt64) (g : GateResult) (eq : E) : E :=
  let h := channelValue s w g
  eq*(h 0*h 1+h 2)

def busValue (s : Standalone.Layout) (w : Nat → UInt64) (f : Frontier) (g : GateResult) : E :=
  let h := factor s w f.beta g
  eqEval (g.instances++g.components++g.operands.slot) f.point *
    (h false 0*h false 1 + f.mix*(h true 0*h true 1))

def wrongTail (s : Standalone.Layout) (w : Nat → UInt64) (f : Frontier) (g : GateResult)
    (n eq p : E) (bit : List E) (merged : Option (List E × E)) : Prop :=
  n ≠ nativeValue s w g eq ∨ ¬BooleanFits s w g bit merged ∨ p ≠ busValue s w f g ∨
    ∃ i, endpointError s w g.endpoints i ≠ 0

/-- Exact semantics of one accepted ABC read. The scalar triple is fixed before any
subsequent challenges. The history predicate can include the already bound WHIR root. -/
noncomputable def abcSpec (P : List Ev → Prop) (stable : ∀ h x, P h → P (h++[Ev.read x]))
    (v eq k : E) (T : ℝ≥0∞ := 0) (budget : T ≤ εmsg := by exact zero_le) :
    Spec (abc v eq k) P (fun xs h ↦ P h ∧ ∃ a b c, xs=[a,b,c] ∧ v=eq*(a*b+k*c)) εmsg 0 T := by
  have read : Spec VerifierProgram.readScalar P (fun _ ↦ P) εmsg 0 0 := Spec.readE stable zero_le
  have last : Spec VerifierProgram.readScalar P (fun _ ↦ P) εmsg 0 T := Spec.readE stable budget
  unfold abc
  refine read.bind' fun a ↦ read.bind' fun b ↦ last.bind' fun c ↦ ?_
  let post := fun (xs : List E) h ↦ P h ∧ ∃ a b c, xs=[a,b,c] ∧ v=eq*(a*b+k*c)
  have gate : Spec (VerifierProgram.require (v=eq*(a*b+k*c))) P (fun _ ↦ post [a,b,c]) εmsg T T :=
    Spec.require fun _ hp good ↦ ⟨hp,a,b,c,rfl,good⟩
  exact gate.bind' fun _ ↦ Spec.ret (Post := post) [a,b,c]

private theorem prod_pair (x y : E) : prodE [x,y] = x*y := by simp [prodE]

theorem retained {s : Standalone.Layout} (w : Nat → UInt64) (f : Frontier) (g : GateResult)
    {n eq p : E} {bit : List E} {merged : Option (List E × E)} (r l t : List E)
    (wrong : wrongTail s w f g n eq p bit merged)
    (abc : ∃ a b c, r=[a,b,c] ∧ n=eq*(a*b+1*c))
    (checked : p=eqEval (g.instances++g.components++g.operands.slot) f.point * (prodE l+f.mix*prodE t)) :
    beforeChild s w f.beta g ⟨r,bit,[],merged⟩ l t := by
  by_contra ok
  have inputs : GatesFit s w g ⟨r,bit,[],merged⟩ ∧ childrenFit s w f.beta g l t ∧
      ¬ ∃ i, endpointError s w g.endpoints i ≠ 0 := by
    simpa only [beforeChild,not_or,not_not] using ok
  obtain ⟨a,b,c,rfl,abc⟩ := abc
  obtain ⟨⟨(ha : a = _),(hb : b = _),(hc : c = _),hbv⟩,⟨hl,ht⟩,he⟩ := inputs
  rcases wrong with bad | bitBad | portBad | endpoint
  · exact bad (by simpa only [nativeValue,one_mul,ha,hb,hc] using abc)
  · exact bitBad hbv
  · exact portBad (by simpa only [busValue,hl,ht,prod_pair] using checked)
  · exact he endpoint

/-- The native ABC and final bus-product reads precede all subsequent batching. This puts
the combined two-root error of those challenges behind an actual prover-message boundary. -/
noncomputable def gateTailOpeningSpec {s : Standalone.Layout} (valid : s.valid = true)
    (keyOk : s.key.admissible = true) (W : Word) (f : Frontier) (g : GateResult)
    (n eq p : E) (bit : List E) (merged : Option (List E × E))
    (width : ∀ previous v, merged = some (previous,v) → previous.length=3) (ood : StackClaim)
    (unique : (answering s.stack s.statement.logInvRate.toNat W ood).Subsingleton)
    (multi : IsMultiaffine s.stack ood.1) :
    Spec (gateTail s f g n eq p bit merged >>= fun out ↦ openGateWitness s out ood)
      (fun h ↦ rootShape s.stack s.statement.logInvRate.toNat W h ∧
        ∀ q ∈ answering s.stack s.statement.logInvRate.toNat W ood,
          wrongTail s (candidateWords q) f g n eq p bit merged)
      (fun tensor _ ↦ s.key.freshValue tensor ≠ tensor.value) εmsg 0 0 := by
  let S := answering s.stack s.statement.logInvRate.toNat W ood
  let P := fun h ↦ rootShape s.stack s.statement.logInvRate.toNat W h ∧
    ∀ q ∈ S, wrongTail s (candidateWords q) f g n eq p bit merged
  have keep : ∀ h x, P h → P (h++[Ev.read x]) := fun _ x hp ↦ ⟨rootShape_read hp.1 x,hp.2⟩
  unfold gateTail
  simp only [VerifierProgram.bind_eq,VerifierProgram.bind_assoc]
  refine (abcSpec P keep n eq 1).bind' ?_
  intro xs
  let P₁ := fun h ↦ P h ∧ ∃ a b c, xs=[a,b,c] ∧ n=eq*(a*b+1*c)
  have keep₁ : ∀ h x, P₁ h → P₁ (h++[Ev.read x]) := fun _ x hp ↦ ⟨keep _ x hp.1,hp.2⟩
  refine (readNSuccSpec P₁ keep₁ zero_le 1).bind' ?_
  intro l
  let P₂ := fun h ↦ l.length=2 ∧ P₁ h
  have keep₂ : ∀ h x, P₂ h → P₂ (h++[Ev.read x]) := fun _ x hp ↦ ⟨hp.1,keep₁ _ x hp.2⟩
  refine (readNSuccSpec P₂ keep₂ err_two_le 1).bind' ?_
  intro t
  let P₃ := fun h ↦ rootShape s.stack s.statement.logInvRate.toNat W h ∧ l.length=2 ∧ t.length=2 ∧
    ∀ q ∈ S, beforeChild s (candidateWords q) f.beta g ⟨xs,bit,[],merged⟩ l t
  have guard : Spec (VerifierProgram.require (p=eqEval (g.instances++g.components++g.operands.slot) f.point *
      (prodE l+f.mix*prodE t))) (fun h ↦ t.length=2 ∧ P₂ h) (fun _ ↦ P₃) εmsg (KeccakGkr.errE 2)
      (KeccakGkr.errE 2) :=
    Spec.require fun _ hp ok ↦ ⟨hp.2.2.1.1,hp.2.1,hp.1,fun q hq ↦
      retained _ f g xs l t (hp.2.2.1.2 q hq) hp.2.2.2 ok⟩
  refine guard.bind' fun _ ↦ ?_
  by_cases fits : l.length=2 ∧ t.length=2
  · exact (busOpeningSpec valid keyOk W f.beta g ⟨xs,bit,[],merged⟩ width l t fits.1 fits.2 ood unique multi).mono
      (fun _ hp ↦ ⟨hp.1,hp.2.2.2⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  · exact Compile.Spec.dead.mono (fun _ hp ↦ fits ⟨hp.2.1,hp.2.2.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end RCSModel.Soundness.GateTail
end
