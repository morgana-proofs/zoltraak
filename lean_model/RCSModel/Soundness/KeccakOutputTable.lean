module

public import RCSModel.Soundness.KeccakOutputSampling

/-! Reshaping the sampled Boolean address into instance, segment and wire.
Both operands of the first equality use this same scalar ordering. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakOutput

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr RCSModel.Standalone
open RCSModel.Accumulator TensorSemantics KeccakEndpoints Finset

def fromAxes (n : Nat) (f : Nat → Nat → Nat → E) (j : Nat) : E :=
  f (j%2^n) (j/2^n%2) (j/2^n/2)

def evaluateAxes (inst wire : List E) (h : E) (f : Nat → Nat → Nat → E) : E :=
  ∑ y ∈ range (2^inst.length), eqIndex inst y *
    ∑ a ∈ range (2^wire.length), eqIndex wire a * ((1+h)*f y 0 a + h*f y 1 a)

private theorem split_mle (lo hi : List E) (f : Nat → E) :
    (∑ i ∈ range (2^(lo.length+hi.length)), eqIndex (lo++hi) i * f i) =
      ∑ y ∈ range (2^lo.length), eqIndex lo y *
        ∑ a ∈ range (2^hi.length), eqIndex hi a * f (y+2^lo.length*a) := by
  rw [pow_add,Nat.mul_comm (2^lo.length),Finset.sum_range_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro a _
  rw [Nat.add_comm (2^lo.length*a),aligned_basis _ _ _ _ (mem_range.mp hy),mul_assoc]

theorem table_eval (inst wire : List E) (h : E) (f : Nat → Nat → Nat → E) :
    (∑ i ∈ range (2^(inst.length+1+wire.length)), eqAt (inst++h::wire) i *
      fromAxes inst.length f i) = evaluateAxes inst wire h f := by
  have length : inst.length+1+wire.length = inst.length+(h::wire).length := by simp; omega
  simp only [← eqIndex_eq_eqAt,length,split_mle,evaluateAxes]
  apply Finset.sum_congr rfl
  intro y hy
  apply congrArg (eqIndex inst y * ·)
  have inside := mem_range.mp hy
  have val (a : Nat) : fromAxes inst.length f (y+2^inst.length*a) = f y (a%2) (a/2) := by
    have div : (y+2^inst.length*a)/2^inst.length = a := by
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt inside,zero_add]
    simp [fromAxes,div,Nat.add_mod,Nat.mod_eq_of_lt inside]
  simp only [val,List.length_cons,sum_cube_succ,eqIndex_eq_eqAt,eqAt_cons]
  apply Finset.sum_congr rfl
  intro a _
  have even : 2*a%2 = 0 := by omega
  have odd : (2*a+1)%2 = 1 := by omega
  have de : 2*a/2 = a := by omega
  have do_ : (2*a+1)/2 = a := by omega
  simp only [even,odd,de,do_,zero_ne_one,ite_false,ite_true]
  ring

theorem evaluateAxes_sub (inst wire : List E) (h : E) (f g : Nat → Nat → Nat → E) :
    evaluateAxes inst wire h (fun y t a ↦ f y t a - g y t a) =
      evaluateAxes inst wire h f - evaluateAxes inst wire h g := by
  have linear (y t : Nat) : (1+h)*(f y 0 t-g y 0 t)+h*(f y 1 t-g y 1 t) =
      ((1+h)*f y 0 t+h*f y 1 t)-((1+h)*g y 0 t+h*g y 1 t) := by ring
  simp only [evaluateAxes,linear]
  simp only [mul_sub,Finset.sum_sub_distrib]

def outputBits (s : Standalone.Layout) (words : Nat → UInt64) (id : Nat) (y t a : Nat) :=
  endpointBit s words id true (decide (t = 1)) y a

def roundBits (s : Standalone.Layout) (words : Nat → UInt64) (id : Nat) (y t a : Nat) : E :=
  if a < 1600 then
    bitE (KeccakRewind.stages (initialStates s words id) (s.statement.counts.getD id 0).toNat 12 t y a)
  else 0

/-- The dyadic table sampled by the verifier compares the committed output
to the true rounds at the exact same extension-field query. -/
theorem difference_eval {s : Standalone.Layout} (valid : s.valid = true) (keyOk : s.key.admissible = true)
    (words : Nat → UInt64) {id : Nat} {c : Component} (comp : s.key.components[id]? = some c)
    (keccak : c.keccak = true) (inst wire : List E) (h : E) (width : wire.length = 11)
    (wireWidth : 13 ≤ s.key.inputBits) (instWidth : inst.length ≤ s.header.instanceBits.toNat)
    (idInside : id < 2^s.key.componentBits) :
    (∑ i ∈ range (2^(inst.length+1+wire.length)), eqAt (inst++h::wire) i *
      difference s words id inst.length i) =
      Opening.endpointRead s words (statePoint s id inst wire h true) -
        evaluateAxes inst wire h (roundBits s words id) := by
  have val := table_eval inst wire h (fun y t a ↦ outputBits s words id y t a-roundBits s words id y t a)
  have flat : difference s words id inst.length = fromAxes inst.length
      (fun y t a ↦ outputBits s words id y t a-roundBits s words id y t a) := rfl
  rw [flat,val,evaluateAxes_sub]
  apply congrArg (· - evaluateAxes inst wire h (roundBits s words id))
  rw [read_as_lanes valid keyOk words comp keccak inst wire h true width wireWidth instWidth idInside]
  simp only [evaluateAxes,outputBits,width]
  rfl

end RCSModel.Soundness.KeccakOutput
end
