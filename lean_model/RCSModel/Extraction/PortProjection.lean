module

public import RCSModel.Extraction.PortMasks

/-! Coefficient-by-coefficient correctness of the mixed port projection.
Physical columns here always denote bits in the original component frame. -/

@[expose] public section
namespace RCSModel.Extraction.PermCS.NativeAgreement

open RCSModel.R1CSKeccakPermCS

def Projection.linear (p : Projection) (column : Nat) : F128 :=
  (p.whole.map (fun w ↦ if column/64 = w then basis (column%64) else 0)).sum +
  (p.bits.map (fun (j,mask) ↦ if column = j then word_to_F128 mask.toUInt64 else 0)).sum

theorem Projection.linear_append (p q : Projection) (column : Nat) :
    (p.append q).linear column = p.linear column + q.linear column := by
  simp only [Projection.linear,Projection.append,List.map_append,List.sum_append]
  abel

private theorem at_index (l : List Nat) (unique : l.Nodup) (index : Nat) (v : F128) :
    (l.map fun j ↦ if index = j then v else 0).sum = if index ∈ l then v else 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ⟨absent,rest⟩ := List.nodup_cons.mp unique
    by_cases h : index = x
    · subst x; simp [ih rest,absent]
    · simp [ih rest,h]

private theorem masks_indexed (rows : Array BitForm) (source : Nat) :
    ((List.range 64).map fun b ↦ columnMask rows (64*source+b)).zipIdx =
      (List.range 64).map fun b ↦ (columnMask rows (64*source+b),b) := by
  apply List.ext_getElem <;> simp

private theorem residual_sum (rows : Array BitForm) (source column : Nat) (bits : List Nat) :
    (((bits.map fun b ↦ (columnMask rows (64*source+b),b)).filterMap fun (mask,b) ↦
      if mask = 0 then none else some (64*source+b,mask)).map fun (j,mask) ↦
        if column = j then word_to_F128 mask.toUInt64 else 0).sum =
    (bits.map (fun b ↦ if column = 64*source+b then (PortWord.affine rows).linear column else 0)).sum := by
  induction bits with
  | nil => simp
  | cons b bits ih =>
    by_cases zero : columnMask rows (64*source+b) = 0
    · simp only [List.map_cons,List.filterMap_cons,zero,ite_true,List.sum_cons,ih]
      by_cases eq : column = 64*source+b
      · simp only [eq,ite_true,← columnMask_exact,zero,show word_to_F128 (0 : Nat).toUInt64 = 0 from rfl,zero_add]
      · simp only [eq,ite_false,zero_add]
    · simp only [List.map_cons,List.filterMap_cons,zero,ite_false,List.sum_cons,ih]
      by_cases eq : column = 64*source+b
      · simp only [eq,ite_true,columnMask_exact]
      · simp only [eq,ite_false]

theorem projectWord_linear (rows : Array BitForm) (source column : Nat) :
    (projectWord rows source).linear column =
      if column/64 = source then (PortWord.affine rows).linear column else 0 := by
  unfold projectWord
  dsimp only
  split
  next full =>
    by_cases eq : column/64 = source
    · have hc : 64*source+column%64 = column := by omega
      have h := whole_columns full (⟨column%64,by omega⟩ : Fin 64)
      rw [show 64*source+(⟨column%64,by omega⟩ : Fin 64).val = column from hc] at h
      simp [Projection.linear,eq,h]
    · simp [Projection.linear,eq]
  next sparse =>
    simp only [Projection.linear,List.map_nil,List.sum_nil,zero_add,masks_indexed,residual_sum]
    have switcher (b : Nat) (mem : b ∈ List.range 64) : column = 64*source+b ↔
        column/64 = source ∧ column%64 = b := by
      have := List.mem_range.mp mem
      omega
    by_cases hit : column/64 = source
    · rw [ite_eq_left hit]
      trans ((List.range 64).map fun b ↦ if column%64 = b then (PortWord.affine rows).linear column else 0).sum
      · congr 1
        apply List.map_congr_left
        intro b mem
        simp [(switcher b mem),hit]
      · simp [at_index _ List.nodup_range,Nat.mod_lt column (show 0 < 64 by decide)]
    · rw [ite_eq_right hit]
      apply List.sum_eq_zero
      intro v hv
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
      simp [(switcher b hb),hit]

theorem projection_linear (word : PortWord) (column : Nat) :
    (projection word).linear column = word.linear column := by
  cases word with
  | constant w => simp [projection,Projection.linear,PortWord.linear]
  | witness w => simp [projection,Projection.linear,PortWord.linear]
  | affine rows =>
    have folded (sources : List Nat) :
        ((sources.map (projectWord rows)).foldr Projection.append ⟨[],[]⟩).linear column =
          (sources.map fun w ↦ if column/64 = w then (PortWord.affine rows).linear column else 0).sum := by
      induction sources with
      | nil => simp [Projection.linear]
      | cons x xs ih => simp [Projection.linear_append,projectWord_linear,ih]
    rw [projection,folded,at_index _ (show (sourceWords rows).Nodup from List.nodup_dedup _)]
    split
    · rfl
    next absent =>
      symm
      apply List.sum_eq_zero
      intro v hv
      obtain ⟨⟨row,b⟩,mem,rfl⟩ := List.mem_map.mp hv
      have noIndex : column ∉ row.terms.toList := by
        intro found
        apply absent
        simp only [sourceWords,List.mem_dedup,List.mem_mergeSort,List.mem_flatMap,List.mem_map]
        have inside : row ∈ rows.toList.zipIdx.map Prod.fst := List.mem_map.mpr ⟨(row,b),mem,rfl⟩
        exact ⟨row,by simpa using inside,column,found,rfl⟩
      simp [List.count_eq_zero.mpr noIndex]

end RCSModel.Extraction.PermCS.NativeAgreement
