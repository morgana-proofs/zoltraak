module

public import RCSModel.Accumulator.ProgramTensor

/-! Equality and coincidence weights at cube indices, with explicit padding. -/
@[expose] public section
namespace RCSModel.Accumulator.TensorSemantics

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr

theorem booleanPoint_eq_bitsE (bits index : Nat) : booleanPoint bits index = bitsE index bits := by
  induction bits generalizing index with
  | zero => rfl
  | succ bits ih => simp only [booleanPoint,bitsE,Nat.mod_two_eq_one_iff_testBit_zero,ih]

theorem eqIndex_booleanPoint (bits row index : Nat) (row_bound : row < 2^bits)
    (index_bound : index < 2^bits) :
    eqIndex (booleanPoint bits row) index = if index = row then 1 else 0 := by
  rw [eqIndex_eq_eqAt,booleanPoint_eq_bitsE]
  exact eqAt_bitsE_lt row_bound index_bound

theorem eqEval_booleanPoint (point : List E) (index : Nat) :
    eqEval point (booleanPoint point.length index) = eqIndex point index := by
  rw [eqIndex_eq_basis]
  induction point generalizing index with
  | nil => simp [booleanPoint,eqEval,basis]
  | cons r rs ih =>
    simp only [List.length_cons,booleanPoint,eqEval_cons,basis]
    rw [ih]
    have plus : (1:E)+r+1 = r := by
      have : (1:E)+1 = 0 := CharTwo.add_self_eq_zero 1
      linear_combination this
    split_ifs <;> simp only [plus,add_zero]

theorem triple_booleanPoint (a b : List E) (length : a.length = b.length) (index : Nat) :
    triple a b (booleanPoint a.length index) = eqIndex a index*eqIndex b index := by
  induction a generalizing b index with
  | nil =>
    have : b = [] := List.length_eq_zero_iff.mp length.symm
    subst b
    simp [triple,prodE,booleanPoint,eqIndex_eq_basis,basis]
  | cons x xs ih =>
    cases b with
    | nil => simp at length
    | cons y ys =>
      simp only [List.length_cons] at length
      simp only [List.length_cons,booleanPoint,triple_cons,eqIndex_eq_basis,basis]
      rw [ih ys (by omega)]
      simp only [eqIndex_eq_basis]
      have double : (1:E)+1 = 0 := CharTwo.add_self_eq_zero 1
      split_ifs <;> simp only [double,add_zero,mul_zero,mul_one,zero_add] <;> ring

theorem kernelAt_eqIndex (point : List E) (index : Nat) (bound : index < 2^point.length) :
    (eqKernel point).getD index 0 = eqIndex point index := by
  rw [eqKernel_getD,ite_eq_left bound,eqIndex_eq_eqAt]

theorem booleanPoint_append (left right index : Nat) :
    booleanPoint (left+right) index = booleanPoint left index ++ booleanPoint right (index/2^left) := by
  induction left generalizing index with
  | zero => simp [booleanPoint]
  | succ left ih =>
    simp only [Nat.succ_add,booleanPoint,ih,List.cons_append,pow_succ,Nat.div_div_eq_div_mul]
    rw [Nat.mul_comm (2^left) 2]

theorem booleanPoint_mod (bits index : Nat) :
    booleanPoint bits (index%2^bits) = booleanPoint bits index := by
  induction bits generalizing index with
  | zero => rfl
  | succ bits ih =>
    simp only [booleanPoint,Nat.testBit_mod_two_pow,Nat.zero_lt_succ,decide_true,Bool.true_and]
    congr 1
    rw [show 2^(bits+1) = 2*2^bits by rw [pow_succ,Nat.mul_comm],Nat.mod_mul_right_div_self,ih]

theorem booleanPoint_aligned (left right low high : Nat) (bound : low < 2^left) :
    booleanPoint (left+right) (low+2^left*high) = booleanPoint left low ++ booleanPoint right high := by
  rw [booleanPoint_append]
  have rem : (low+2^left*high)%2^left = low := by simp [Nat.add_mod,Nat.mod_eq_of_lt bound]
  have quo : (low+2^left*high)/2^left = high := by
    rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt bound,zero_add]
  rw [← booleanPoint_mod left (low+2^left*high),rem,quo]

theorem booleanPoint_take (bits take index : Nat) (bound : take ≤ bits) :
    (booleanPoint bits index).take take = booleanPoint take index := by
  have length : bits = take+(bits-take) := by omega
  rw [length,booleanPoint_append]
  simpa only [booleanPoint_length] using (List.take_left (l₁ := booleanPoint take index)
    (l₂ := booleanPoint (bits-take) (index/2^take)))

theorem booleanPoint_drop (bits drop index : Nat) (bound : drop ≤ bits) :
    (booleanPoint bits index).drop drop = booleanPoint (bits-drop) (index/2^drop) := by
  have length : bits = drop+(bits-drop) := by omega
  rw [length,booleanPoint_append]
  simpa only [booleanPoint_length,Nat.add_sub_cancel_left] using (List.drop_left (l₁ := booleanPoint drop index)
    (l₂ := booleanPoint (bits-drop) (index/2^drop)))

end RCSModel.Accumulator.TensorSemantics
end
