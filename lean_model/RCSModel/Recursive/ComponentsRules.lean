module

public import RCSModel.Recursive.Components
public import RCSModel.Recursive.Arithmetic

/-! The ordinary-natural cursor rules obtained after decoding the deployed
carry constraints. These rules compose directly with Recursive.Partition. -/

@[expose] public section
namespace RCSModel.Recursive.Components

/-- The six child additions enforce a nontrivial proper subrange. The
nonnegative `other` witness proves there is at least one row outside it. -/
theorem child_proper_of_additions {n start finish two gap tail outside other : Nat}
    (hTwo : start+2 = two) (hGap : two+gap = finish) (hTail : finish+tail = n)
    (hOutside : start+tail = outside) (hOther : other+1 = outside) :
    start < finish ∧ finish ≤ n ∧ 2 ≤ finish-start ∧ finish-start < n := by
  omega

theorem singleton_advances {start next : Nat} (increment : start+1 = next) : start < next := by
  omega

theorem singleton_partition_step (rows : List Row) {start : Nat} {parts : List (List Row)}
    (inside : start < rows.length)
    (rest : Partition rows.length (rows.drop (start+1)) parts) :
    Partition rows.length (rows.drop start) ([rows[start]] :: parts) := by
  rw [List.drop_eq_getElem_cons inside]
  exact .single rows[start] rest

theorem done_partition (rows : List Row) : Partition rows.length (rows.drop rows.length) [] := by
  simpa using (Partition.done : Partition rows.length [] [])

/-- The ROM slice has exactly the arithmetic child length; duplicate public
rows are retained because slicing uses addresses, not set membership. -/
theorem child_slice_length (rows : List Row) {start finish : Nat}
    (ordered : start ≤ finish) (bounded : finish ≤ rows.length) :
    ((rows.drop start).take (finish-start)).length = finish-start := by
  simp only [List.length_take, List.length_drop]
  omega

/-- A child cursor step composes with an already partitioned suffix using the
actual contiguous sublist of public signer rows. -/
theorem child_partition_step (rows : List Row) {start finish : Nat} {parts : List (List Row)}
    (ordered : start ≤ finish) (bounded : finish ≤ rows.length)
    (two : 2 ≤ finish-start) (proper : finish-start < rows.length)
    (rest : Partition rows.length (rows.drop finish) parts) :
    Partition rows.length (rows.drop start)
      ((rows.drop start).take (finish-start) :: parts) := by
  have length := child_slice_length rows ordered bounded
  have tail : (rows.drop start).drop (finish-start) = rows.drop finish := by
    rw [List.drop_drop]
    congr 1
    omega
  have joined : Partition rows.length
      ((rows.drop start).take (finish-start) ++ rows.drop finish)
      ((rows.drop start).take (finish-start) :: parts) :=
    Partition.child (by simpa [length] using two) (by simpa [length] using proper) rest
  rw [← tail, List.take_append_drop] at joined
  exact joined

end RCSModel.Recursive.Components
