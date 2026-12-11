module

public import RCSModel.Accumulator.Targets
public import RCSModel.Standalone.Opening

/-! The program key's four-axis universal matrix is a single sparse Boolean
tensor. Its affine source selector occupies the low source coordinate. -/
@[expose] public section
namespace RCSModel.Accumulator.TensorSemantics

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr

theorem aligned_basis (left right : List E) (low high : Nat) (bound : low < 2^left.length) :
    eqIndex (left++right) (low+2^left.length*high) = eqIndex left low*eqIndex right high := by
  simp only [eqIndex_eq_eqAt]
  rw [eqAt_append,eqAt_mod left]
  have rem : (low+2^left.length*high)%2^left.length = low := by
    simp [Nat.add_mod,Nat.mod_eq_of_lt bound]
  have quo : (low+2^left.length*high)/2^left.length = high := by
    rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt bound,zero_add]
  rw [rem,quo]

theorem split_basis (point : List E) (bits low high : Nat)
    (enough : bits ≤ point.length) (bound : low < 2^bits) :
    eqIndex point (low+2^bits*high) = eqIndex (point.take bits) low*eqIndex (point.drop bits) high := by
  have len : (point.take bits).length = bits := by simp only [List.length_take,Nat.min_eq_left enough]
  have split := aligned_basis (point.take bits) (point.drop bits) low high (by rw [len]; exact bound)
  simpa only [List.take_append_drop,len] using split

def entryIndex (s : Shape) (entry : Standalone.Entry) : Nat :=
  entry.channel.val + 8*(entry.row + 2^s.outputBits*(entry.sourceIndex + 2^(1+s.inputBits)*entry.component))

def programEntries (key : Standalone.Key) : List SparseEntry :=
  key.allEntries.map fun entry ↦ ⟨entryIndex key.toShape entry,entry.coefficient⟩

/-- Only lower-axis bounds are required. The top component axis uses exactly
the same low-bit convention as the current verifier matrix evaluation. -/
def EntryBounds (key : Standalone.Key) : Prop :=
  ∀ entry ∈ key.allEntries, entry.row < 2^key.outputBits ∧
    entry.sourceIndex < 2^(1+key.inputBits)

theorem entry_basis (key : Standalone.Key) (entry : Standalone.Entry) (point : List E)
    (length : point.length = key.tensorBits)
    (row : entry.row < 2^key.outputBits) (source : entry.sourceIndex < 2^(1+key.inputBits)) :
    eqIndex point (entryIndex key.toShape entry) =
      eqIndex (point.take 3) entry.channel * eqIndex ((point.drop 3).take key.outputBits) entry.row *
      eqIndex ((point.drop (3+key.outputBits)).take (1+key.inputBits)) entry.sourceIndex *
      eqIndex ((point.drop (3+key.outputBits)).drop (1+key.inputBits)) entry.component := by
  have dimensions : point.length = 4+key.outputBits+key.inputBits+key.componentBits := length
  have p0 : 3 ≤ point.length := by omega
  have p1 : key.outputBits ≤ (point.drop 3).length := by simp only [List.length_drop]; omega
  have p2 : 1+key.inputBits ≤ ((point.drop 3).drop key.outputBits).length := by
    simp only [List.length_drop]; omega
  unfold entryIndex
  change eqIndex point (entry.channel.val+2^3*(entry.row+2^key.outputBits*(entry.sourceIndex+
    2^(1+key.inputBits)*entry.component))) = _
  rw [split_basis point 3 _ _ p0 (by simp)]
  rw [split_basis (point.drop 3) key.outputBits _ _ p1 row,
    split_basis ((point.drop 3).drop key.outputBits) (1+key.inputBits) _ _ p2 source]
  simp only [List.drop_drop]
  ring

/-- The stored program tensor is exactly the standalone verifier's universal
matrix evaluator, not a newly introduced or approximated matrix. -/
theorem program_evaluate (key : Standalone.Key) (bounds : EntryBounds key)
    (point : List E) (length : point.length = key.tensorBits) :
    evaluate (programEntries key) point = key.matrix point := by
  unfold evaluate programEntries Standalone.Key.matrix
  simp only [List.map_map]
  apply congrArg (sumE : List E → E)
  apply List.map_congr_left
  intro entry member
  dsimp only [Function.comp_apply]
  rw [entry_basis key entry point length (bounds entry member).1 (bounds entry member).2]
  ring

end RCSModel.Accumulator.TensorSemantics
end
