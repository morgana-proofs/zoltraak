module

public import RCSModel.Soundness.KeccakProduct
public import LeanVM.ToMathlib.Finset

/-! Live-state semantics for the actual two-segment Keccak component. Padding
states remain zero at every round; iota is applied only to a live instance. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakStates

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Finset RCSModel.Standalone RCSModel.Soundness.KeccakPadding RCSModel.Soundness.KeccakProduct

def ZeroPadding (states : States) (count : Nat) : Prop :=
  ∀ half index, count ≤ index → ∀ wire, states half index wire = false

def after (states : States) (count depth : Nat) : States := fun half index wire =>
  if index < count then roundB (keccakRC.getD (depth+12*half) 0) (states half index) wire else false

theorem after_zeroPadding (states : States) (count depth : Nat) : ZeroPadding (after states count depth) count := by
  intro half index inactive wire
  simp [after,Nat.not_lt.mpr inactive]

theorem zero_chi (wire : Nat) : chiB (Lb (fun _ => false)) wire = false := by
  simp [chiB,Lb,thetaB,colB]

theorem after_bit (states : States) (count depth half index wire : Nat) (zero : ZeroPadding states count) :
    bitE (after states count depth half index wire) =
      bitE (chiB (Lb (states half index)) wire) +
        if index < count then bitE (iotaB (keccakRC.getD (depth+12*half) 0) wire) else 0 := by
  by_cases live : index < count
  · simp [after,live,roundB,bitE_xor]
  · have empty : states half index = (fun _ => false) := funext (zero half index (Nat.le_of_not_gt live))
    simp [after,live,empty,zero_chi]

/-- Reindex the donor's half-last polynomial to the native half-first pack.
The algebraic state names are unchanged; only the equality coordinates move. -/
theorem half_split (high : List E) (half : E) (f : Nat → Nat → E) :
    (∑ packed ∈ range (2^(high.length+1)), eqAt (high++[half]) packed *
      f (packed/2^high.length) (packed%2^high.length)) =
    ∑ segment ∈ range 2, eqAt [half] segment *
      ∑ group ∈ range (2^high.length), eqAt high group * f segment group := by
  rw [pow_succ,mul_comm (2^high.length) 2,Finset.sum_range_mul]
  apply Finset.sum_congr rfl
  intro segment _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro group member
  have bounded : group < 2^high.length := Finset.mem_range.mp member
  have quotient : (2^high.length*segment+group)/2^high.length = segment := by
    rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt bounded,zero_add]
  have rem : (2^high.length*segment+group)%2^high.length = group := by
    simp [Nat.add_mod,Nat.mod_eq_of_lt bounded]
  rw [eqAt_append,quotient,rem,eqAt_mod high]
  rw [rem]
  ring

/-- A native χ claim is a weighted sum of the two segments, the instance
packs, the sixteen RMFE lanes, and the 1600 state positions. -/
def value (states : States) (high : List E) (half : E) (mu weights : List E) : E :=
  ∑ segment ∈ range 2, eqAt [half] segment * ∑ group ∈ range (2^high.length), eqAt high group *
    ∑ low ∈ range 16, mu.getD low 0 *
      ∑ wire ∈ range 1600, weights.getD wire 0 * bitE (states segment (low+16*group) wire)

theorem value_eq_claimSum (states : States) (high : List E) (half : E) (mu weights : List E) :
    value states high half mu weights = claimSum states high.length (high++[half]) mu weights := by
  symm
  simpa only [claimSum,stAt,value] using half_split high half
    (fun segment group => ∑ low ∈ range 16, mu.getD low 0 * ∑ wire ∈ range 1600,
      weights.getD wire 0 * bitE (states segment (low+16*group) wire))

theorem projection_sum (states : States) (high : List E) (half : E) (mu weights : List E) :
    (∑ low ∈ range 16, mu.getD low 0 * projE (rmfeProject.getD low 0)
      (Gpoly states high.length (high++[half]) weights)) =
      value (fun segment index wire => chiB (Lb (states segment index)) wire) high half mu weights := by
  have first : (∑ low ∈ range 16, mu.getD low 0 * projE (rmfeProject.getD low 0)
      (Gpoly states high.length (high++[half]) weights)) =
      ∑ packed ∈ range (2^(high.length+1)), eqAt (high++[half]) packed *
        ∑ low ∈ range 16, mu.getD low 0 * ∑ wire ∈ range 1600,
          weights.getD wire 0 * bitE (chiB (Lb (stAt states high.length packed low)) wire) := by
    have project (low : Nat) (inside : low ∈ range 16) :
        mu.getD low 0 * projE (rmfeProject.getD low 0)
          (Gpoly states high.length (high++[half]) weights) =
        mu.getD low 0 * ∑ packed ∈ range (2^(high.length+1)), eqAt (high++[half]) packed *
          ∑ wire ∈ range 1600, weights.getD wire 0 * bitE (chiB (Lb (stAt states high.length packed low)) wire) := by
      rw [projE_Gpoly states high.length (high++[half]) weights (Finset.mem_range.mp inside)]
    rw [Finset.sum_congr rfl project]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro packed _
    apply Finset.sum_congr rfl
    intro low _
    apply Finset.sum_congr rfl
    intro wire _
    ring
  rw [first]
  simpa only [value,stAt] using half_split high half
    (fun segment group => ∑ low ∈ range 16, mu.getD low 0 * ∑ wire ∈ range 1600,
      weights.getD wire 0 * bitE (chiB (Lb (states segment (low+16*group))) wire))

theorem after_dot (states : States) (count depth segment index : Nat) (zero : ZeroPadding states count)
    (weights : List E) :
    (∑ wire ∈ range 1600, weights.getD wire 0 * bitE (after states count depth segment index wire)) =
      (∑ wire ∈ range 1600, weights.getD wire 0 * bitE (chiB (Lb (states segment index)) wire)) +
      if index < count then iotaW (keccakRC.getD (depth+12*segment) 0) weights else 0 := by
  simp_rw [after_bit states count depth segment index _ zero]
  by_cases live : index < count
  · simp only [live,ite_true,mul_add,Finset.sum_add_distrib,sum_iotaB]
  · simp only [live,ite_false,add_zero]

/-- Zero-padded round semantics gives exactly the native projected target.
The constant correction contains every live lane once, even for n<16 or a
partial last pack. -/
theorem after_value (states : States) (count depth : Nat) (zero : ZeroPadding states count)
    (high : List E) (half : E) (mu weights : List E) (width : mu.length = 16)
    (wide : 64 ≤ weights.length) (fits : count ≤ 16*2^high.length) :
    value (after states count depth) high half mu weights =
      (∑ low ∈ range 16, mu.getD low 0 * projE (rmfeProject.getD low 0)
        (Gpoly states high.length (high++[half]) weights)) +
      ChiClaim.iota weights depth half * activeWeight mu high count := by
  rw [projection_sum]
  have active := activeWeight_sum mu high count width fits
  simp only [RCSModel.Accumulator.TensorSemantics.eqIndex_eq_eqAt] at active
  have bits : ∑ segment ∈ range 2, eqAt [half] segment *
      iotaW (keccakRC.getD (depth+12*segment) 0) weights = ChiClaim.iota weights depth half := by
    rw [iota_half weights depth half wide]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,mul_zero,add_zero,mul_one,
      eqAt_cons,eqAt_nil]
    norm_num
  unfold value
  simp_rw [after_dot states count depth _ _ zero weights]
  simp only [mul_add,Finset.sum_add_distrib]
  apply congrArg (fun correction : E =>
    value (fun segment index wire => chiB (Lb (states segment index)) wire) high half mu weights + correction)
  rw [← bits,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro segment _
  simp only [active,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro group _
  apply Finset.sum_congr rfl
  intro low _
  have order : low+16*group = 16*group+low := Nat.add_comm _ _
  rw [order]
  split <;> simp_all
  ring

theorem target_eq_value (states : States) (count depth : Nat) (claim : ChiClaim)
    (zero : ZeroPadding states count) (half : E) (high : List E) (point : claim.pack = half::high)
    (width : claim.mu.length = 16) (wide : 64 ≤ claim.weights.length) (fits : count ≤ 16*2^high.length) :
    target states high.length count depth claim = value (after states count depth) high half claim.mu claim.weights := by
  rw [after_value states count depth zero high half claim.mu claim.weights width wide fits]
  simp only [target,honestPolynomial,donorPoint,point,List.drop_succ_cons,List.drop_zero,List.headD_cons]

variable {β : Type} [Finite β] {C : List LeanVM.Protocol.Compile.Ev → Set β}
    {L : Nat} {ε : ENNReal}

/-- The actual native product stage, with its premise now stated as a false
claim about real zero-padded Keccak states after the round. -/
noncomputable def productSpecification (stable : Stable C)
    (size : ∀ h, (C h).ncard ≤ L) (carry : β → Prop) (states : β → States)
    (count depth : Nat) (claim : ChiClaim) (half : E) (high : List E)
    (point : claim.pack = half::high) (zeros : ∀ candidate, ZeroPadding (states candidate) count)
    (width : claim.mu.length = 16) (wide : 64 ≤ claim.weights.length) (fits : count ≤ 16*2^high.length)
    (budget : (2 : ENNReal)⁻¹ ^ grindingBits (productBits-1) * ((L : ENNReal)*errE 46) ≤ ε) :
    LeanVM.Protocol.Compile.Spec (KeccakProduct.program count depth claim)
      (Doomed C (fun candidate =>
        claim.value = value (after (states candidate) count depth) high half claim.mu claim.weights ∧ carry candidate))
      (fun result h => Doomed C (fun candidate =>
        result.2 = (honestPolynomial (states candidate) high.length claim).eval result.1 ∧ carry candidate) h) ε 0 0 :=
  (KeccakProduct.specification stable size carry states high.length count depth claim width budget).mono
    (fun _ doom => doom.mono fun candidate ⟨correct,kept⟩ =>
      ⟨correct.trans (target_eq_value (states candidate) count depth claim (zeros candidate) half high point width wide fits),kept⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl

end RCSModel.Soundness.KeccakStates
end
