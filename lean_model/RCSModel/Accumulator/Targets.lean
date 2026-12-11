module

public import RCSModel.Accumulator.JointSemantics

/-! Boolean-cube identities connecting the actual accumulator weights with
stored sparse matrices and their incoming matrix claims. -/
@[expose] public section
namespace RCSModel.Accumulator.TensorSemantics

open LeanVM.Parameters LeanVM.Protocol.Verifier

def booleanPoint : Nat → Nat → List E
  | 0, _ => []
  | n+1, index => (if index.testBit 0 then 1 else 0)::booleanPoint n (index/2)

@[simp] theorem booleanPoint_length (n index : Nat) : (booleanPoint n index).length = n := by
  induction n generalizing index <;> simp [booleanPoint, *]

theorem cube_sum_congr (n : Nat) (f g : List E → E)
    (equal : ∀ point, point.length = n → f point = g point) : Cube.sum n f = Cube.sum n g := by
  induction n generalizing f g with
  | zero => exact equal [] rfl
  | succ n ih =>
    exact congrArg₂ (·+·) (ih _ _ (fun point h ↦ equal (0::point) (by simp [h])))
      (ih _ _ (fun point h ↦ equal (1::point) (by simp [h])))

/-- A basis factor on the Boolean cube selects precisely its indexed row.
This is a finite identity and needs no degree assumption on the other factor. -/
theorem cube_basis_select (n : Nat) (weight : List E → E) (index : Nat) :
    Cube.sum n (fun cube ↦ weight cube*basis cube index) = weight (booleanPoint n index) := by
  induction n generalizing weight index with
  | zero => simp [Cube.sum,basis,booleanPoint]
  | succ n ih =>
    simp only [Cube.sum,basis,booleanPoint]
    have double : (1:E)+1 = 0 := CharTwo.add_self_eq_zero 1
    split_ifs
    · simp only [mul_zero,zero_mul,one_mul,cube_sum_zero,zero_add]
      rw [ih]
    · simp only [add_zero,mul_zero,double,zero_mul,one_mul,cube_sum_zero,add_zero]
      rw [ih]

/-- Sparse application of a runtime weight, without materializing its dense
equality tables. This is the actual matrix functional accumulated by a claim. -/
def contraction (entries : List SparseEntry) (bits : Nat) (weight : List E → E) : E :=
  sumE (entries.map fun entry ↦ entry.coefficient*weight (booleanPoint bits entry.index))

theorem contraction_eq_cube (entries : List SparseEntry) (bits : Nat) (weight : List E → E) :
    contraction entries bits weight = Cube.sum bits (fun cube ↦ weight cube*evaluate entries cube) := by
  induction entries with
  | nil => simp [contraction,evaluate_nil,sumE,cube_sum_zero]
  | cons entry entries ih =>
    have cons : contraction (entry::entries) bits weight =
        entry.coefficient*weight (booleanPoint bits entry.index)+contraction entries bits weight := by
      simp only [contraction,sumE,← List.sum_eq_foldl,List.map_cons,List.sum_cons]
    rw [cons,ih]
    simp only [evaluate_cons,mul_add]
    rw [cube_sum_add]
    apply congrArg (fun z : E ↦ z+Cube.sum bits (fun cube ↦ weight cube*evaluate entries cube))
    simp only [eqIndex_eq_basis]
    have rearrange : ∀ cube, weight cube*(entry.coefficient*basis cube entry.index) =
      entry.coefficient*(weight cube*basis cube entry.index) := by intro cube; ring
    simp only [rearrange]
    rw [cube_sum_scale,cube_basis_select]

theorem contraction_eq_evaluate (entries : List SparseEntry) (point : List E) :
    contraction entries point.length (eqEval point) = evaluate entries point := by
  rw [contraction_eq_cube,cube_evaluate_reproduce]

theorem cube_sum_append (n m : Nat) (f : List E → E) :
    Cube.sum (n+m) f = Cube.sum n (fun left ↦ Cube.sum m (fun right ↦ f (left++right))) := by
  induction n generalizing f with
  | zero => simp only [Nat.zero_add,Cube.sum,List.nil_append]
  | succ n ih =>
    rw [Nat.succ_add,Cube.sum,ih,ih]
    rfl

/-- Zero padding extends a functional to the common joint cube at unit mass. -/
theorem cube_sum_padding (bits extra : Nat) (f : List E → E) :
    Cube.sum (bits+extra) (fun point ↦ f (point.take bits)*eqIndex (point.drop bits) 0) =
      Cube.sum bits f := by
  rw [cube_sum_append]
  apply cube_sum_congr bits
  intro left hleft
  have same : ∀ right, f ((left++right).take bits)*eqIndex ((left++right).drop bits) 0 =
      f left*eqIndex right 0 := by
    intro right
    rw [← hleft,List.take_left,List.drop_left]
  calc
    _ = Cube.sum extra (fun right ↦ f left*basis right 0) := by
      apply congrArg (Cube.sum extra)
      funext right
      rw [same,eqIndex_eq_basis]
    _ = _ := cube_basis_select extra (fun _ ↦ f left) 0

theorem cube_joint_split (s : Shape) (children : List FoldChild) (weights : List E)
    (tensor keccak : List SparseEntry) :
    Cube.sum (max s.tensorBits matrixBits) (Cube.joint s children weights (evaluate tensor) (evaluate keccak)) =
      Cube.sum s.tensorBits (fun point ↦ (terminalWeights s point children weights).1*evaluate tensor point) +
      Cube.sum matrixBits (fun point ↦ (terminalWeights s point children weights).2*evaluate keccak point) := by
  have same : ∀ point, Cube.joint s children weights (evaluate tensor) (evaluate keccak) point =
      ((terminalWeights s (point.take s.tensorBits) children weights).1*evaluate tensor (point.take s.tensorBits))*
        eqIndex (point.drop s.tensorBits) 0 +
      ((terminalWeights s (point.take matrixBits) children weights).2*evaluate keccak (point.take matrixBits))*
        eqIndex (point.drop matrixBits) 0 := by
    intro point
    simp only [Cube.joint,terminalValue,terminal_tensor_take,terminal_keccak_take]
  change Cube.sum (max s.tensorBits matrixBits)
    (fun point ↦ Cube.joint s children weights (evaluate tensor) (evaluate keccak) point) = _
  simp only [same]
  rw [cube_sum_add]
  have t : max s.tensorBits matrixBits = s.tensorBits+(max s.tensorBits matrixBits-s.tensorBits) := by omega
  have k : max s.tensorBits matrixBits = matrixBits+(max s.tensorBits matrixBits-matrixBits) := by omega
  apply congrArg₂ (·+·)
  · rw [t]
    exact cube_sum_padding s.tensorBits _ (fun point ↦
      (terminalWeights s point children weights).1*evaluate tensor point)
  · rw [k]
    exact cube_sum_padding matrixBits _ (fun point ↦
      (terminalWeights s point children weights).2*evaluate keccak point)

end RCSModel.Accumulator.TensorSemantics
end
