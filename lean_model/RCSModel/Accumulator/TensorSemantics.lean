module

public import RCSModel.Accumulator.Sparse

/-! Algebraic properties of the actual sparse tensor representation. -/
@[expose] public section
namespace RCSModel.Accumulator.TensorSemantics

open LeanVM.Parameters LeanVM.Protocol.Verifier

private theorem fold_add (l : List E) (c : E) : l.foldl (·+·) c = c+l.sum := by
  induction l generalizing c with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons,ih,List.sum_cons]; ring

private theorem fold_mul (l : List E) (c : E) : l.foldl (·*·) c = c*l.prod := by
  induction l generalizing c with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons,ih,List.prod_cons]; ring

theorem basis_append (left right : List E) (index : Nat) :
    basis (left ++ right) index = basis left index * basis right (index/2^left.length) := by
  induction left generalizing index with
  | nil => simp [basis]
  | cons r rs ih =>
    simp only [List.cons_append,basis,ih,List.length_cons,pow_succ,
      Nat.div_div_eq_div_mul]
    rw [Nat.mul_comm (2^rs.length) 2]
    ring

/-- A direct, affine polynomial for one coordinate of a basis function. -/
noncomputable def basisPolynomial (bound tail : List E) (index : Nat) : Polynomial E :=
  Polynomial.C (basis bound index * basis tail (index / 2^bound.length / 2)) *
    (if (index / 2^bound.length).testBit 0 then Polynomial.X else 1+Polynomial.X)

theorem eval_basisPolynomial (bound tail : List E) (index : Nat) (r : E) :
    (basisPolynomial bound tail index).eval r = basis (bound ++ r::tail) index := by
  rw [basis_append,basis]
  simp only [basisPolynomial,Polynomial.eval_mul,Polynomial.eval_C]
  split_ifs <;> simp <;> ring

theorem degree_basisPolynomial (bound tail : List E) (index : Nat) :
    (basisPolynomial bound tail index).natDegree ≤ 1 := by
  unfold basisPolynomial
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  split_ifs
  · exact Polynomial.natDegree_X_le
  · exact (Polynomial.natDegree_add_le _ _).trans (by simp)

/-- An affine polynomial in each coordinate, with no unproved multilinearity
premise. This certificate is closed under sparse sums. -/
structure CoordinateAffine (f : List E → E) where
  polynomial : List E → List E → Polynomial E
  eval : ∀ bound tail r, (polynomial bound tail).eval r = f (bound ++ r::tail)
  degree : ∀ bound tail, (polynomial bound tail).natDegree ≤ 1

noncomputable def CoordinateAffine.basis (index : Nat) :
    CoordinateAffine (fun point ↦ basis point index) where
  polynomial bound tail := basisPolynomial bound tail index
  eval bound tail r := eval_basisPolynomial bound tail index r
  degree bound tail := degree_basisPolynomial bound tail index

noncomputable def CoordinateAffine.const (c : E) : CoordinateAffine (fun _ ↦ c) where
  polynomial _ _ := Polynomial.C c
  eval _ _ _ := by simp
  degree _ _ := by simp

noncomputable def CoordinateAffine.add {f g : List E → E}
    (a : CoordinateAffine f) (b : CoordinateAffine g) :
    CoordinateAffine (fun point ↦ f point + g point) where
  polynomial bound tail := a.polynomial bound tail + b.polynomial bound tail
  eval bound tail r := by simp [a.eval,b.eval]
  degree bound tail := (Polynomial.natDegree_add_le _ _).trans
    (max_le (a.degree bound tail) (b.degree bound tail))

noncomputable def CoordinateAffine.scale {f : List E → E}
    (a : CoordinateAffine f) (c : E) : CoordinateAffine (fun point ↦ c*f point) where
  polynomial bound tail := Polynomial.C c * a.polynomial bound tail
  eval bound tail r := by simp [a.eval]
  degree bound tail := (Polynomial.natDegree_C_mul_le _ _).trans (a.degree bound tail)

noncomputable def CoordinateAffine.congr {f g : List E → E}
    (a : CoordinateAffine f) (equal : ∀ point, f point = g point) : CoordinateAffine g where
  polynomial := a.polynomial
  eval bound tail r := (a.eval bound tail r).trans (equal _)
  degree := a.degree

/-- The product of two actual multilinear functions has individual degree two. -/
noncomputable def CoordinateAffine.product {f g : List E → E}
    (a : CoordinateAffine f) (b : CoordinateAffine g) :
    Cube.CoordinateQuadratic (fun point ↦ f point*g point) where
  polynomial bound tail := a.polynomial bound tail * b.polynomial bound tail
  eval bound tail r := by simp [a.eval,b.eval]
  degree bound tail := Polynomial.natDegree_mul_le.trans
    (by have := a.degree bound tail; have := b.degree bound tail; omega)

@[simp] theorem evaluate_nil (point : List E) : evaluate [] point = 0 := rfl

@[simp] theorem evaluate_cons (entry : SparseEntry) (entries : List SparseEntry) (point : List E) :
    evaluate (entry::entries) point = entry.coefficient*eqIndex point entry.index + evaluate entries point := by
  simp [evaluate,sumE,fold_add]

/-- Sparse MLEs, including the stored Keccak round matrix, carry a derived
affine certificate rather than an assumed degree bound. -/
noncomputable def affine_evaluate (entries : List SparseEntry) : CoordinateAffine (evaluate entries) := by
  induction entries with
  | nil => exact .const 0
  | cons entry entries ih =>
    exact ((CoordinateAffine.basis entry.index).scale entry.coefficient |>.add ih).congr
      (fun point ↦ by simp [eqIndex_eq_basis])

theorem cube_sum_add (n : Nat) (f g : List E → E) :
    Cube.sum n (fun point ↦ f point+g point) = Cube.sum n f + Cube.sum n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [Cube.sum,ih]; ring

theorem cube_sum_scale (n : Nat) (c : E) (f : List E → E) :
    Cube.sum n (fun point ↦ c*f point) = c*Cube.sum n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [Cube.sum,ih]; ring

@[simp] theorem cube_sum_zero (n : Nat) : Cube.sum n (fun _ ↦ (0:E)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Cube.sum,ih,add_zero]

theorem eqEval_cons (x z : E) (a b : List E) :
    eqEval (x::a) (z::b) = (1+x+z)*eqEval a b := by
  simp [eqEval,fold_mul]

/-- Boolean-cube reproduction for the equality basis. No injectivity or index
bound is needed: like the deployed evaluator, only low point bits are used. -/
theorem cube_basis_reproduce (point : List E) (index : Nat) :
    Cube.sum point.length (fun cube ↦ eqEval point cube*basis cube index) = basis point index := by
  induction point generalizing index with
  | nil => simp [Cube.sum,basis,eqEval]
  | cons r rs ih =>
    simp only [List.length_cons,Cube.sum,eqEval_cons,basis]
    have double : (1:E)+1 = 0 := CharTwo.add_self_eq_zero 1
    have plus : (1:E)+r+1 = r := by linear_combination double
    split_ifs with h
    · simp only [mul_zero,zero_mul,add_zero,plus,one_mul,cube_sum_zero,zero_add]
      simp_rw [mul_assoc]
      rw [cube_sum_scale,ih]
    · simp only [add_zero,double,mul_zero,zero_mul,one_mul,cube_sum_zero]
      simp_rw [mul_assoc]
      rw [cube_sum_scale,ih]

/-- The inherited tensor/Keccak point claim is exactly the Boolean-cube
contraction used by the accumulator, for every stored sparse matrix. -/
theorem cube_evaluate_reproduce (entries : List SparseEntry) (point : List E) :
    Cube.sum point.length (fun cube ↦ eqEval point cube*evaluate entries cube) =
      evaluate entries point := by
  induction entries with
  | nil => simp only [evaluate_nil,mul_zero,cube_sum_zero]
  | cons entry entries ih =>
    simp only [evaluate_cons,mul_add]
    rw [cube_sum_add,ih]
    apply congrArg (fun z : E ↦ z + evaluate entries point)
    simp only [eqIndex_eq_basis]
    have rearrange : ∀ cube, eqEval point cube*(entry.coefficient*basis cube entry.index) =
      entry.coefficient*(eqEval point cube*basis cube entry.index) := by intro cube; ring
    simp only [rearrange]
    rw [cube_sum_scale,cube_basis_reproduce]

end RCSModel.Accumulator.TensorSemantics
end
