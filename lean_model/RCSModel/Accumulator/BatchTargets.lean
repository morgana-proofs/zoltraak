module

public import RCSModel.Accumulator.Targets

/-! One scalar per incoming claim and a single cube target for the entire batch. -/
@[expose] public section
namespace RCSModel.Accumulator.TensorSemantics

open LeanVM.Parameters LeanVM.Protocol.Verifier

private theorem sumE_eq_sum (list : List E) : sumE list = list.sum := by
  simp only [sumE,← List.sum_eq_foldl]

theorem contraction_cons (entry : SparseEntry) (entries : List SparseEntry) (bits : Nat)
    (f : List E → E) : contraction (entry::entries) bits f =
      entry.coefficient*f (booleanPoint bits entry.index)+contraction entries bits f := by
  simp only [contraction,sumE_eq_sum,List.map_cons,List.sum_cons]

theorem contraction_add (entries : List SparseEntry) (bits : Nat) (f g : List E → E) :
    contraction entries bits (fun point ↦ f point+g point) =
      contraction entries bits f+contraction entries bits g := by
  simp only [contraction,sumE_eq_sum,mul_add,List.sum_map_add]

theorem contraction_scale (entries : List SparseEntry) (bits : Nat) (c : E) (f : List E → E) :
    contraction entries bits (fun point ↦ c*f point) = c*contraction entries bits f := by
  induction entries with
  | nil => simp [contraction,sumE]
  | cons entry entries ih => rw [contraction_cons,contraction_cons,ih]; ring

@[simp] theorem contraction_zero (entries : List SparseEntry) (bits : Nat) :
    contraction entries bits (fun _ ↦ 0) = 0 := by simp [contraction,sumE_eq_sum]

theorem contraction_take (entries : List SparseEntry) (bits : Nat) (f : List E → E) :
    contraction entries bits (fun point ↦ f (point.take bits)) = contraction entries bits f := by
  unfold contraction
  apply congrArg (sumE : List E → E)
  apply List.map_congr_left
  intro entry _
  have take : (booleanPoint bits entry.index).take bits = booleanPoint bits entry.index :=
    List.take_of_length_le (by rw [booleanPoint_length])
  exact congrArg (fun point ↦ entry.coefficient*f point) take

theorem contraction_listSum {α : Type} (entries : List SparseEntry) (bits : Nat)
    (list : List α) (f : α → List E → E) :
    contraction entries bits (fun point ↦ sumE (list.map fun x ↦ f x point)) =
      sumE (list.map fun x ↦ contraction entries bits (f x)) := by
  induction list with
  | nil => simp [sumE_eq_sum,contraction_zero]
  | cons x xs ih =>
    simp only [List.map_cons,sumE_eq_sum,List.sum_cons]
    rw [contraction_add]
    simpa only [sumE_eq_sum] using congrArg (fun z:E ↦ contraction entries bits (f x)+z) ih

/-- Actual incoming claim values, before they are asserted by a prover. The
fresh values are contractions of exactly the runtime fresh/chi weights. -/
def actualValues (s : Shape) (tensor keccak : List SparseEntry) (child : FoldChild) : List E :=
  [contraction tensor s.tensorBits (eqEval child.inherited.tensor.point),
   contraction tensor s.tensorBits (child.fresh.weight s),
   contraction keccak matrixBits (eqEval child.inherited.keccakPoint)] ++
    child.keccak.map fun q ↦ contraction keccak matrixBits q.weight

@[simp] theorem actualValues_length (s : Shape) (tensor keccak : List SparseEntry) (child : FoldChild) :
    (actualValues s tensor keccak child).length = child.arity := by
  simp only [actualValues,FoldChild.arity,List.length_append,List.length_map,List.length_cons,List.length_nil]

private theorem dot_cons (a b : E) (left right : List E) :
    dot (a::left) (b::right) = a*b+dot left right := by
  change sumE ((a*b)::List.zipWith (·*·) left right) = a*b+sumE (List.zipWith (·*·) left right)
  simp only [sumE_eq_sum,List.sum_cons]

theorem dot_append_split (left right weights : List E) :
    dot (left++right) weights = dot left weights+dot right (weights.drop left.length) := by
  induction left generalizing weights with
  | nil => simp [dot]
  | cons a left ih =>
    cases weights with
    | nil => simp [dot]
    | cons b weights =>
      simp only [List.cons_append,dot_cons,List.length_cons,List.drop_succ_cons,ih]
      ring

theorem dot_take_right (values weights : List E) :
    dot values (weights.take values.length) = dot values weights := by
  induction values generalizing weights with
  | nil => rfl
  | cons a values ih =>
    cases weights with
    | nil => rfl
    | cons b weights => simp only [List.length_cons,List.take_succ_cons,dot_cons,ih]

theorem dot_map_zip {α : Type} (list : List α) (f : α → E) (weights : List E) :
    dot (list.map f) weights = sumE ((list.zip weights).map fun (q,v) ↦ v*f q) := by
  induction list generalizing weights with
  | nil => rfl
  | cons q list ih =>
    cases weights with
    | nil => simp [dot,sumE]
    | cons v weights =>
      simp only [List.map_cons,List.zip_cons_cons,dot_cons,ih,sumE_eq_sum,List.sum_cons]
      ring

theorem dot_three (a b c : E) (tail weights : List E) :
    dot ([a,b,c]++tail) weights = weights.getD 0 0*a + weights.getD 1 0*b +
      weights.getD 2 0*c + dot tail (weights.drop 3) := by
  have cons (x : E) (xs ws : List E) : dot (x::xs) ws = ws.getD 0 0*x+dot xs (ws.drop 1) := by
    cases ws with
    | nil => simp only [dot,List.zipWith_nil_right,List.foldl_nil,List.getD_nil,zero_mul,zero_add,List.drop_nil]
    | cons y ys => simp only [dot_cons,List.getD_cons_zero,List.drop_succ_cons,List.drop_zero]; rw [mul_comm x y]
  simp only [List.cons_append,List.nil_append,cons,List.drop_drop,
    List.getD_eq_getElem?_getD,List.getElem?_drop]
  ring

/-- Splitting weights into consecutive child segments changes neither their
order nor their independent batching coefficients. -/
theorem terminal_contraction (s : Shape) (children : List FoldChild) (weights : List E)
    (tensor keccak : List SparseEntry) :
    contraction tensor s.tensorBits (fun point ↦ (terminalWeights s point children weights).1) +
      contraction keccak matrixBits (fun point ↦ (terminalWeights s point children weights).2) =
      dot (children.flatMap (actualValues s tensor keccak)) weights := by
  induction children generalizing weights with
  | nil => simp only [terminalWeights,contraction_zero,List.flatMap_nil,dot,List.zipWith_nil_left,List.foldl_nil,add_zero]
  | cons child rest ih =>
    rw [List.flatMap_cons,dot_append_split]
    rw [← dot_take_right (actualValues s tensor keccak child) weights,actualValues_length]
    simp only [actualValues,dot_three,dot_map_zip]
    simp only [terminalWeights,contraction_add,contraction_scale,contraction_take,
      contraction_listSum]
    rw [← ih]
    ring

/-- Exact Boolean-cube target identity for all children and all scalar lists.
There is no iterative pairwise fold: all claims occur in this one dot product. -/
theorem joint_cube_target (s : Shape) (children : List FoldChild) (weights : List E)
    (tensor keccak : List SparseEntry) :
    Cube.sum (max s.tensorBits matrixBits)
      (Cube.joint s children weights (evaluate tensor) (evaluate keccak)) =
        dot (children.flatMap (actualValues s tensor keccak)) weights := by
  rw [cube_joint_split,← contraction_eq_cube,← contraction_eq_cube,terminal_contraction]

/-- Semantic validity uses the actual fixed matrices and actual incoming
weights, not a separately postulated multilinear presentation. -/
def ValidChild (s : Shape) (tensor keccak : List SparseEntry) (child : FoldChild) : Prop :=
  actualValues s tensor keccak child = child.values

/-- Point claims and fresh matrix functionals discharge the input obligations
individually. The inherited claims evaluate T/K at their actual supplied points. -/
theorem validChild_of_claims (s : Shape) (tensor keccak : List SparseEntry) (child : FoldChild)
    (tensor_length : child.inherited.tensor.point.length = s.tensorBits)
    (keccak_length : child.inherited.keccakPoint.length = matrixBits)
    (inherited_tensor : child.inherited.tensor.value = evaluate tensor child.inherited.tensor.point)
    (fresh : child.fresh.value = contraction tensor s.tensorBits (child.fresh.weight s))
    (inherited_keccak : child.inherited.keccakValue = evaluate keccak child.inherited.keccakPoint)
    (rounds : ∀ q ∈ child.keccak, q.value = contraction keccak matrixBits q.weight) :
    ValidChild s tensor keccak child := by
  have t : contraction tensor s.tensorBits (eqEval child.inherited.tensor.point) =
      child.inherited.tensor.value := by
    rw [← tensor_length,contraction_eq_evaluate,← inherited_tensor]
  have k : contraction keccak matrixBits (eqEval child.inherited.keccakPoint) =
      child.inherited.keccakValue := by
    rw [← keccak_length,contraction_eq_evaluate,← inherited_keccak]
  unfold ValidChild actualValues FoldChild.values
  rw [t,k,← fresh]
  apply congrArg (fun list : List E ↦ [child.inherited.tensor.value,child.fresh.value,
    child.inherited.keccakValue]++list)
  apply List.map_congr_left
  intro q member
  exact (rounds q member).symm

theorem valid_joint_target (s : Shape) (children : List FoldChild) (weights : List E)
    (tensor keccak : List SparseEntry) (valid : ∀ child ∈ children, ValidChild s tensor keccak child) :
    Cube.sum (max s.tensorBits matrixBits)
      (Cube.joint s children weights (evaluate tensor) (evaluate keccak)) =
        dot (children.flatMap FoldChild.values) weights := by
  rw [joint_cube_target]
  apply congrArg (fun values ↦ dot values weights)
  change (children.map (actualValues s tensor keccak)).flatten = (children.map FoldChild.values).flatten
  apply congrArg List.flatten
  apply List.map_congr_left
  exact valid

end RCSModel.Accumulator.TensorSemantics
end
