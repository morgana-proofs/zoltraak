module

public import RCSModel.XMSS.WotsDecoder

/-! Linear lookup maps, evaluated on the certified one-hot WOTS decoder. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

def lookupForm (table : Fin 8 → UInt64) (bit : Fin 64) : BitForm :=
  ⟨false,(((List.finRange 8).filter fun i => (table i).toBitVec.getLsb bit).map
    fun i => 512+i.val).toArray⟩

def lookupWord (table : Fin 8 → UInt64) : Array BitForm := Array.ofFn (lookupForm table)

private theorem filter_sum {α} (l : List α) (predicate : α → Bool) (f : α → ZMod 2) :
    ((l.filter predicate).map f).sum = (l.map fun x => if predicate x then f x else 0).sum := by
  induction l with
  | nil => rfl
  | cons head tail ih =>
    cases h : predicate head <;> simp [h,ih]

/-- Sparse lookup coefficients select the table word without expanding a truth table. -/
theorem lookupForm_evaluation {wires : Nat} (frame : Frame wires) (fits : 520 ≤ wires)
    (active : Fin 8)
    (selectors : ∀ index : Fin 8, frame ⟨512+index.val,by omega⟩ = if index=active then 1 else 0)
    (table : Fin 8 → UInt64) (bit : Fin 64) :
    evalBitForm (lookupForm table bit) frame = bitField ((table active).toBitVec.getLsb bit) := by
  let predicate := fun index : Fin 8 => (table index).toBitVec.getLsb bit
  let columns := fun index : Fin 8 => (⟨512+index.val,by omega⟩ : Fin wires)
  have terms := evalBitForm_terms (((List.finRange 8).filter predicate).map columns) frame false
  simp only [List.map_map] at terms
  change evalBitForm (lookupForm table bit) frame =
    (((List.finRange 8).filter predicate).map fun index => frame (columns index)).sum+0 at terms
  rw [terms,add_zero,filter_sum]
  change ((List.ofFn fun index : Fin 8 => if predicate index then frame (columns index) else 0).sum) = _
  rw [List.sum_ofFn]
  simp_rw [show ∀ index,frame (columns index)=if index=active then 1 else 0 from selectors]
  rw [Finset.sum_eq_single active]
  · change (if predicate active then (if active=active then 1 else 0) else 0) = bitField (predicate active)
    simp only [ite_true]
    rfl
  · intro index _ different
    simp [different]
  · simp

/-- The whole 64-bit affine lookup word equals the selected machine-word constant. -/
theorem lookupWord_evaluation {wires : Nat} (frame : Frame wires) (fits : 520 ≤ wires)
    (active : Fin 8)
    (selectors : ∀ index : Fin 8, frame ⟨512+index.val,by omega⟩ = if index=active then 1 else 0)
    (table : Fin 8 → UInt64) : affineWord (lookupWord table) frame = table active := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro index bound
  let bit : Fin 64 := ⟨index,bound⟩
  change (affineWord (lookupWord table) frame).toBitVec.getLsb bit = (table active).toBitVec.getLsb bit
  rw [affineWord_getLsb (lookupWord table) frame bit (by simp [lookupWord])]
  simp only [lookupWord,Array.getElem_ofFn,lookupForm_evaluation frame fits active selectors]
  cases value : (table active).toBitVec.getLsb bit <;> simp [bitField]

end RCSModel.XMSS.Production
