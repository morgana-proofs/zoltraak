module

public import RCSModel.Extraction.MixedPortRows
public import RCSModel.Extraction.BooleanRows

/-! The bit-view compiler emits one sparse entry for every occurrence in an
output-bit expression. The verifier's F128 contraction cancels even
multiplicities and packs the resulting bits in their output word. -/

@[expose] public section
namespace RCSModel.Extraction.PermCS.NativeAgreement

open RCSModel.R1CSKeccakPermCS

private theorem row_value {n : Nat} (w : Fin n → UInt64) (terms : List Nat) (b : Nat) :
    (∑ c : Fin (64*n), (if terms.count c.val % 2 = 1 then basis b else 0) *
      (frameOfWords w).toField c) = (terms.map (fun j ↦ basis b * bitValue w j)).sum := by
  have parity (k : Nat) : (if k%2 = 1 then basis b else 0) = basis b * (k : F128) := by
    have h : (k : F128) = embedF2 (k : ZMod 2) := (map_natCast embedF2 k).symm
    rw [h,embedF2_nat]
    split <;> simp_all
  simp_rw [parity]
  induction terms with
  | nil => simp
  | cons j js ih =>
    simp only [List.count_cons,Nat.cast_add,mul_add,add_mul,Finset.sum_add_distrib,ih,List.map_cons,List.sum_cons]
    rw [add_comm]
    apply congrArg (· + (js.map (fun j ↦ basis b * bitValue w j)).sum)
    unfold bitValue
    rw [← nativeBit w j (basis b)]
    apply Finset.sum_congr rfl
    intro c _
    by_cases h : c.val = j <;> simp [h,Ne.symm]

private theorem sum_padded {α : Type} (rows : Array α) (d : α) (f : α → Nat → F128)
    (width : Nat) (fits : rows.size ≤ width) (zero : ∀ i, f d i = 0) :
    ((List.range width).map fun i ↦ f (rows.getD i d) i).sum =
      (rows.toList.zipIdx.map fun (entry,i) ↦ f entry i).sum := by
  have splitWidth : width = rows.size + (width-rows.size) := by omega
  rw [splitWidth,List.range_add,List.map_append,List.sum_append]
  have prefixEq : ((List.range rows.size).map fun i ↦ f (rows.getD i d) i) =
      (rows.toList.zipIdx.map fun (entry,i) ↦ f entry i) := by
    apply List.ext_getElem
    · simp
    · intro i h _
      have fit : i < rows.size := by simpa using h
      simp [Array.getD_eq_getD_getElem?,fit]
  rw [prefixEq]
  apply (add_eq_left (a := _)).mpr
  apply List.sum_eq_zero
  intro x hx
  simp only [List.mem_map,List.mem_range] at hx
  obtain ⟨i,⟨j,_,rfl⟩,rfl⟩ := hx
  simp [Array.getD_eq_getD_getElem?,zero]

private theorem affine_linear_eval {n} (w : Fin n → UInt64) (rows : Array BitForm) (existsRows : rows.size ≤ 64) :
    (∑ c : Fin (64*n), (PortWord.affine rows).linear c.val * (frameOfWords w).toField c) =
      ((List.range 64).map fun b ↦ ((rows.getD b {}).terms.toList.map (fun j ↦ basis b * bitValue w j)).sum).sum := by
  rw [sum_padded rows ({} : BitForm) (fun row b ↦ (row.terms.toList.map (fun j ↦ basis b * bitValue w j)).sum)
    64 existsRows (fun b ↦ by simp)]
  simp only [PortWord.linear]
  induction rows.toList.zipIdx with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨form,b⟩ := x
    simp only [List.map_cons,List.sum_cons,add_mul,Finset.sum_add_distrib,ih,row_value]

private theorem linear_eval {n} (w : Fin n → UInt64) (word : PortWord) (valid : word.valid n = true) :
    (∑ c : Fin (64*n), word.linear c.val * (frameOfWords w).toField c) =
    ((List.range 64).map fun b ↦ ((bitAt word b).terms.toList.map (fun j ↦ basis b * bitValue w j)).sum).sum := by
  cases word with
  | constant v => simp [PortWord.linear,bitAt]
  | affine rows =>
    simp only [PortWord.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
    exact affine_linear_eval w rows valid.1
  | witness s =>
    change (∑ c : Fin (64*n), (if c.val/64 = s then basis (c.val%64) else 0) * (frameOfWords w).toField c) =
      ((List.range 64).map fun b ↦ ([64*s+b].map (fun j ↦ basis b * bitValue w j)).sum).sum
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,expanded_word]
    simpa only [one_mul,wordValue] using nativeWord w s 1

theorem bit_port {n} (w : Fin n → UInt64) (word : PortWord) (valid : word.valid n = true)
    (layout : Layout) (bit : layout.view = .bit) (pureView : layout.booleanWords = none)
    (id channel row : Nat) :
    ((lowerPort id channel row layout word).map (sparseValue (bitValue w))).sum =
      (∑ c : Fin (64*n), word.linear c.val * (frameOfWords w).toField c) + word.affineConstant := by
  simp only [lowerPort,pureView,bit,List.map_append,List.sum_append,emit_eval,Option.elim,mul_one,constant_exact]
  rw [linear_eval w word valid]
  apply congrArg (· + word.affineConstant)
  induction List.range 64 with
  | nil => simp
  | cons b bs ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]
    apply congrArg (· + _)
    induction (bitAt word b).terms.toList with
    | nil => simp
    | cons j js ihj =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,emit_eval,Option.elim,ihj,
        List.map_cons,List.sum_cons,basis]

end RCSModel.Extraction.PermCS.NativeAgreement
