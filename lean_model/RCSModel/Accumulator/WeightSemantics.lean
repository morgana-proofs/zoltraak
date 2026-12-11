module

public import RCSModel.Accumulator.TensorSemantics
public import LeanVM.Protocol.Keccak.Multilinear

/-! The actual accumulator weights are multilinear, including tuple rows,
component coincidence selectors, and the live Keccak chi views. -/
@[expose] public section
namespace RCSModel.Accumulator.TensorSemantics

open LeanVM.Parameters LeanVM.Protocol.Verifier

private theorem take_before (bound tail : List E) (r : E) (n : Nat) (h : n ≤ bound.length) :
    (bound ++ r::tail).take n = bound.take n := by
  simp [List.take_append,Nat.sub_eq_zero_of_le h]

private theorem take_after (bound tail : List E) (r : E) (n : Nat) (h : bound.length < n) :
    (bound ++ r::tail).take n = bound ++ r::tail.take (n-bound.length-1) := by
  rw [List.take_append,List.take_of_length_le (by omega),List.take_cons (by omega)]

private theorem drop_before (bound tail : List E) (r : E) (n : Nat) (h : n ≤ bound.length) :
    (bound ++ r::tail).drop n = bound.drop n ++ r::tail := by
  simp [List.drop_append,Nat.sub_eq_zero_of_le h]

private theorem drop_after (bound tail : List E) (r : E) (n : Nat) (h : bound.length < n) :
    (bound ++ r::tail).drop n = tail.drop (n-bound.length-1) := by
  rw [List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append,List.drop_cons (by omega)]

/-- Restricting a multilinear function to a prefix preserves multilinearity. -/
noncomputable def CoordinateAffine.take {f : List E → E} (a : CoordinateAffine f) (n : Nat) :
    CoordinateAffine (fun point ↦ f (point.take n)) where
  polynomial bound tail := if n ≤ bound.length then Polynomial.C (f (bound.take n))
    else a.polynomial bound (tail.take (n-bound.length-1))
  eval bound tail r := by
    split_ifs with h
    · simp [take_before bound tail r n h]
    · rw [a.eval,take_after bound tail r n (by omega)]
  degree bound tail := by split_ifs; simp; exact a.degree _ _

/-- Binding/removing a fixed prefix also preserves multilinearity. -/
noncomputable def CoordinateAffine.drop {f : List E → E} (a : CoordinateAffine f) (n : Nat) :
    CoordinateAffine (fun point ↦ f (point.drop n)) where
  polynomial bound tail := if n ≤ bound.length then a.polynomial (bound.drop n) tail
    else Polynomial.C (f (tail.drop (n-bound.length-1)))
  eval bound tail r := by
    split_ifs with h
    · rw [a.eval,drop_before bound tail r n h]
    · simp [drop_after bound tail r n (by omega)]
  degree bound tail := by split_ifs; exact a.degree _ _; simp

/-- A product on disjoint consecutive coordinate blocks is still multilinear.
This is why padding contributes no additional individual degree. -/
noncomputable def CoordinateAffine.concat {f g : List E → E}
    (a : CoordinateAffine f) (b : CoordinateAffine g) (n : Nat) :
    CoordinateAffine (fun point ↦ f (point.take n)*g (point.drop n)) where
  polynomial bound tail := if h : n ≤ bound.length then
    Polynomial.C (f (bound.take n)) * b.polynomial (bound.drop n) tail
    else a.polynomial bound (tail.take (n-bound.length-1)) *
      Polynomial.C (g (tail.drop (n-bound.length-1)))
  eval bound tail r := by
    split_ifs with h
    · simp only [Polynomial.eval_mul,Polynomial.eval_C,b.eval,
        take_before bound tail r n h,drop_before bound tail r n h]
    · simp only [Polynomial.eval_mul,Polynomial.eval_C,a.eval,
        take_after bound tail r n (by omega),drop_after bound tail r n (by omega)]
  degree bound tail := by
    split_ifs
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (b.degree _ _)
    · exact (Polynomial.natDegree_mul_C_le _ _).trans (a.degree _ _)

noncomputable def CoordinateAffine.head (a b : E) :
    CoordinateAffine (fun point ↦ a+b*point.headD 0) where
  polynomial bound _ := match bound with
    | [] => Polynomial.C a + Polynomial.C b * Polynomial.X
    | x::_ => Polynomial.C (a+b*x)
  eval bound tail r := by cases bound <;> simp
  degree bound _ := by
    cases bound
    · exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    · simp only [Polynomial.natDegree_C]; omega

theorem eqEval_nil_left (point : List E) : eqEval [] point = 1 := rfl

theorem eqEval_nil_right (fixed : List E) : eqEval fixed [] = 1 := by
  simp [eqEval]

noncomputable def eqEvalPolynomial : List E → List E → List E → Polynomial E
  | [], _, _ => 1
  | x::xs, [], tail => Polynomial.C (eqEval xs tail) *
      (Polynomial.C (1+x)+Polynomial.X)
  | x::xs, y::bound, tail => Polynomial.C (1+x+y) * eqEvalPolynomial xs bound tail

theorem eqEvalPolynomial_eval (fixed bound tail : List E) (r : E) :
    (eqEvalPolynomial fixed bound tail).eval r = eqEval fixed (bound++r::tail) := by
  induction fixed generalizing bound with
  | nil => simp [eqEvalPolynomial,eqEval_nil_left]
  | cons x xs ih =>
    cases bound with
    | nil => simp [eqEvalPolynomial,eqEval_cons]; ring
    | cons y bound => simp only [eqEvalPolynomial,Polynomial.eval_mul,Polynomial.eval_C,
        List.cons_append,eqEval_cons,ih]

theorem eqEvalPolynomial_degree (fixed bound tail : List E) :
    (eqEvalPolynomial fixed bound tail).natDegree ≤ 1 := by
  induction fixed generalizing bound with
  | nil => simp [eqEvalPolynomial]
  | cons x xs ih =>
    cases bound with
    | nil =>
      apply (Polynomial.natDegree_C_mul_le _ _).trans
      exact (Polynomial.natDegree_add_le _ _).trans (by simp)
    | cons y bound => exact (Polynomial.natDegree_C_mul_le _ _).trans (ih bound)

/-- Equality with a fixed point is affine even on truncated lists. -/
noncomputable def CoordinateAffine.eqEval (fixed : List E) :
    CoordinateAffine (fun point ↦ eqEval fixed point) where
  polynomial := eqEvalPolynomial fixed
  eval := eqEvalPolynomial_eval fixed
  degree := eqEvalPolynomial_degree fixed

theorem eqEval_comm (a b : List E) : eqEval a b = eqEval b a := by
  induction a generalizing b with
  | nil => simp [eqEval_nil_left,eqEval_nil_right]
  | cons x xs ih =>
    cases b with
    | nil => simp [eqEval_nil_left,eqEval_nil_right]
    | cons y ys => rw [eqEval_cons,eqEval_cons,ih]; ring

theorem triple_cons (x y z : E) (a b c : List E) :
    triple (x::a) (y::b) (z::c) = ((1+x)*(1+y)*(1+z)+x*y*z)*triple a b c := by
  simp only [triple,List.zip_cons_cons,List.map_cons,prodE,← List.prod_eq_foldl,List.prod_cons]

noncomputable def triplePolynomial : List E → List E → List E → List E → Polynomial E
  | [], _, _, _ => 1
  | _, [], _, _ => 1
  | x::xs, y::ys, [], tail => Polynomial.C (triple xs ys tail) *
      (Polynomial.C ((1+x)*(1+y)) + Polynomial.C ((1+x)*(1+y)+x*y)*Polynomial.X)
  | x::xs, y::ys, z::bound, tail =>
      Polynomial.C ((1+x)*(1+y)*(1+z)+x*y*z)*triplePolynomial xs ys bound tail

theorem triplePolynomial_eval (a b bound tail : List E) (r : E) :
    (triplePolynomial a b bound tail).eval r = triple a b (bound++r::tail) := by
  induction a generalizing b bound with
  | nil => simp [triplePolynomial,triple,prodE]
  | cons x xs ih =>
    cases b with
    | nil => simp [triplePolynomial,triple,prodE]
    | cons y ys =>
      cases bound with
      | nil => simp [triplePolynomial,triple_cons]; ring
      | cons z bound => simp only [triplePolynomial,Polynomial.eval_mul,Polynomial.eval_C,
          List.cons_append,triple_cons,ih]

theorem triplePolynomial_degree (a b bound tail : List E) :
    (triplePolynomial a b bound tail).natDegree ≤ 1 := by
  induction a generalizing b bound with
  | nil => simp [triplePolynomial]
  | cons x xs ih =>
    cases b with
    | nil => simp [triplePolynomial]
    | cons y ys =>
      cases bound with
      | nil =>
        apply (Polynomial.natDegree_C_mul_le _ _).trans
        exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp only [Polynomial.natDegree_C]; omega)
          ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
      | cons z bound => exact (Polynomial.natDegree_C_mul_le _ _).trans (ih ys bound)

noncomputable def CoordinateAffine.triple (a b : List E) :
    CoordinateAffine (fun point ↦ triple a b point) where
  polynomial := triplePolynomial a b
  eval := triplePolynomial_eval a b
  degree := triplePolynomial_degree a b

private theorem sumE_eq_sum (list : List E) : sumE list = list.sum := by
  simp only [sumE,← List.sum_eq_foldl]

noncomputable def CoordinateAffine.listSum {α : Type} (list : List α) (f : α → List E → E)
    (a : ∀ x, CoordinateAffine (f x)) :
    CoordinateAffine (fun point ↦ sumE (list.map fun x ↦ f x point)) := by
  induction list with
  | nil => exact .const 0
  | cons x xs ih =>
    exact ((a x).add ih).congr (fun point ↦ by simp [sumE_eq_sum])

noncomputable def affine_tuple (o : Operands) (s : Shape) :
    CoordinateAffine (fun row ↦
      (sumE (o.gamma.zipIdx.map fun (v,j) ↦ v*eqIndex (row.take (log2Ceil s.tupleWords)) j)) *
      eqEval (o.slot.take s.slotBits) ((row.drop (log2Ceil s.tupleWords)).take s.slotBits) *
      eqIndex (o.slot.drop s.slotBits) 0 *
      eqIndex (row.drop (log2Ceil s.tupleWords+s.slotBits)) 0) := by
  let gamma := CoordinateAffine.listSum o.gamma.zipIdx
    (fun (v,j) point ↦ v*eqIndex point j)
    (fun (v,j) ↦ ((CoordinateAffine.basis j).congr (fun _ ↦ (eqIndex_eq_basis _ _).symm)).scale v)
  let slot := (CoordinateAffine.eqEval (o.slot.take s.slotBits)).concat
    ((CoordinateAffine.basis 0).congr (fun _ ↦ (eqIndex_eq_basis _ _).symm)) s.slotBits
  exact ((gamma.concat slot (log2Ceil s.tupleWords)).scale (eqIndex (o.slot.drop s.slotBits) 0)).congr
    (fun point ↦ by simp only [List.drop_drop]; ring)

/-- All eight native/Boolean/port channels use disjoint channel and row axes. -/
noncomputable def affine_operands (o : Operands) (s : Shape) :
    CoordinateAffine (fun point ↦ o.weight s (point.take 3) (point.drop 3)) := by
  let row (i : Nat) : CoordinateAffine (fun point ↦
      if i < 3 then eqEval point o.native else if i < 6 then eqEval point o.boolean else
      (sumE (o.gamma.zipIdx.map fun (v,j) ↦ v*eqIndex (point.take (log2Ceil s.tupleWords)) j)) *
      eqEval (o.slot.take s.slotBits) ((point.drop (log2Ceil s.tupleWords)).take s.slotBits) *
      eqIndex (o.slot.drop s.slotBits) 0 * eqIndex (point.drop (log2Ceil s.tupleWords+s.slotBits)) 0) := by
    split_ifs
    · exact (CoordinateAffine.eqEval o.native).congr (fun point ↦ eqEval_comm _ _)
    · exact (CoordinateAffine.eqEval o.boolean).congr (fun point ↦ eqEval_comm _ _)
    · exact affine_tuple o s
  exact (CoordinateAffine.listSum (List.range 8) _ (fun i ↦
    (((CoordinateAffine.basis i).congr (fun _ ↦ (eqIndex_eq_basis _ _).symm)).concat (row i) 3).scale
      (o.scales.getD i 0))).congr (fun point ↦ by
        simp only [Operands.weight]
        apply congrArg (sumE : List E → E)
        apply List.map_congr_left
        intro i _
        ring)

/-- The complete fresh tensor weight is multilinear; the source selector and
the triple component selector occupy consecutive, disjoint coordinate blocks. -/
noncomputable def affine_tensor_weight (q : TensorClaim) (s : Shape) :
    CoordinateAffine (q.weight s) := by
  let source := (CoordinateAffine.eqEval q.source).concat
    (CoordinateAffine.triple q.gateComponents q.sourceComponents) (1+s.inputBits)
  exact ((affine_operands q.operands s).concat source (3+s.outputBits)).congr (fun point ↦ by
    simp only [TensorClaim.weight,List.take_take,List.drop_take, Nat.min_eq_left (show 3 ≤ 3+s.outputBits by omega)]
    have sub : 3+s.outputBits-3 = s.outputBits := by omega
    rw [sub]
    ring)

theorem eqIndex_eq_eqAt (point : List E) (index : Nat) :
    eqIndex point index = LeanVM.Protocol.KeccakGkr.eqAt point index := by
  rw [eqIndex_eq_basis]
  induction point generalizing index with
  | nil => rfl
  | cons r rs ih => simp only [basis,LeanVM.Protocol.KeccakGkr.eqAt_cons,
      Nat.mod_two_eq_one_iff_testBit_zero,ih]

/-- Zero outside the allocated equality table is a condition on list length,
not on its values, so lookup remains affine in every challenge. -/
noncomputable def CoordinateAffine.kernelAt (index : Nat) :
    CoordinateAffine (fun point ↦ (eqKernel point).getD index 0) where
  polynomial bound tail := if index < 2^(bound.length+1+tail.length)
    then basisPolynomial bound tail index else 0
  eval bound tail r := by
    rw [LeanVM.Protocol.KeccakGkr.eqKernel_getD]
    simp only [List.length_append,List.length_cons]
    have len : bound.length+(tail.length+1) = bound.length+1+tail.length := by omega
    rw [len]
    split_ifs
    · rw [eval_basisPolynomial,← eqIndex_eq_basis,eqIndex_eq_eqAt]
    · simp
  degree bound tail := by split_ifs; exact degree_basisPolynomial _ _ _; simp

noncomputable def CoordinateAffine.finSum {α : Type} (indices : Finset α) (f : α → List E → E)
    (a : ∀ i, CoordinateAffine (f i)) :
    CoordinateAffine (fun point ↦ ∑ i ∈ indices, f i point) := by
  classical
  exact (CoordinateAffine.listSum indices.toList f a).congr (fun point ↦ by
    simp [sumE_eq_sum])

private theorem dot_cons (a b : E) (left right : List E) :
    dot (a::left) (b::right) = a*b+dot left right := by
  change sumE ((a*b)::List.zipWith (·*·) left right) = a*b+sumE (List.zipWith (·*·) left right)
  simp only [sumE_eq_sum,List.sum_cons]

theorem dot_eq_sum_left (left right : List E) :
    dot left right = ∑ i ∈ Finset.range left.length, left.getD i 0*right.getD i 0 := by
  induction left generalizing right with
  | nil => simp [dot]
  | cons a left ih =>
    cases right with
    | nil => simp [dot]
    | cons b right =>
      rw [dot_cons,ih,List.length_cons,Finset.sum_range_succ']
      simp only [List.getD_cons_succ,List.getD_cons_zero]
      ring

noncomputable def affine_dot_kernel (values : List E) (n : Nat) :
    CoordinateAffine (fun point ↦ dot values ((eqKernel point).take n)) := by
  exact (CoordinateAffine.finSum (Finset.range values.length)
    (fun i point ↦ values.getD i 0 * (if i < n then (eqKernel point).getD i 0 else 0))
    (fun i ↦ if h : i < n then ((CoordinateAffine.kernelAt i).scale (values.getD i 0)).congr
      (fun _ ↦ by simp only [h,ite_true]) else (CoordinateAffine.const 0).congr
      (fun _ ↦ by simp only [h,ite_false,mul_zero]))).congr (fun point ↦ by
        rw [dot_eq_sum_left]
        apply Finset.sum_congr rfl
        intro i _
        simp only [List.getD_eq_getElem?_getD,List.getElem?_take]
        split_ifs <;> rfl)

/-- The optimized live-lane chi selector uses independent bit and lane axes. -/
noncomputable def affine_round_output (q : RoundClaim) : CoordinateAffine q.outputWeight := by
  let lanes := eqKernel (q.output.drop 6)
  let values := (List.range 25).map fun lane ↦
    lanes.getD lane 0 + q.beta*(lanes.getD (keccakAlong (64*lane) 4/64) 0 +
      q.beta*lanes.getD (keccakAlong (64*lane) 3/64) 0)
  exact ((CoordinateAffine.eqEval (q.output.take 6)).concat (affine_dot_kernel values 25) 6).congr
    (fun _ ↦ rfl)

/-- Every actual Keccak round claim weight is multilinear. -/
noncomputable def affine_round_weight (q : RoundClaim) : CoordinateAffine q.weight :=
  ((affine_round_output q).concat (CoordinateAffine.eqEval q.input) wireBits).congr (fun _ ↦ rfl)

end RCSModel.Accumulator.TensorSemantics
end
