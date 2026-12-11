module

public import RCSModel.XMSS.HonestPathSelectors

/-! Completeness of every canonical production path-loop row. -/

set_option maxRecDepth 4096
@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

theorem pathLevel_honest (data : Fin 15 → Nat) (context : Nat)
    (contextBound : context < 2^38) (row : Fin 33) :
    RowSatisfied (natFrame (pathValues data context))
      (addRow 32 (wordBitForm 161 5) (constantBitForm 1) (wordBitForm 576 32) row) := by
  let values := pathValues data context
  let frame := natFrame values
  have oldBound : context/2^33 < 2^5 := by omega
  have newBound : context/2^33+1 < 2^32 := by omega
  have contextWord : (sliceWord frame 128 38).toNat = context :=
    natFrame_sliceWord values (2 : Fin 15) 38 (by decide) contextBound
  have oldWord := sliceWord_subrange frame 128 38 33 5 (by decide) (by decide) (by decide)
  rw [contextWord,Nat.mod_eq_of_lt oldBound] at oldWord
  apply addRows_complete (by decide : 0 < 32) _ _ _ frame _ _ _ (by omega) (by decide) newBound rfl row
  · intro i _
    have bit := wordBitForm_sliceWord_extended frame 161 5 (by decide) (by decide) i
    rw [oldWord] at bit
    exact bit
  · intro i _
    exact constantBitForm_eval frame 1 i
  · intro i hi
    exact natFrame_wordBitForm values (9 : Fin 15) 32 (by decide) i hi

/-- The full254-row classification is satisfied, including all range and selector checks. -/
theorem pathCanonicalRows_honest (data : Fin 15 → Nat) (context : Nat)
    (contextBound : context < 2^38) (row : Nat) (rowBound : row < 254) :
    RowSatisfied (natFrame (pathValues data context)) (pathCanonicalRow row) := by
  let values := pathValues data context
  let frame := natFrame values
  have levelBound : values (9 : Fin 15) < 2^6 := by
    change context/2^33+1 < 2^6
    omega
  by_cases a : row < 26
  · simp only [pathCanonicalRow,a,↓reduceIte]
    apply zeroRow_honest frame ⟨166+row,by omega⟩
    have zero := natFrame_high_bit values (2 : Fin 15) 38 contextBound ⟨38+row,by omega⟩ (by dsimp only; omega)
    convert zero using 1
    congr 1
    exact Fin.ext (by dsimp only; omega)
  · by_cases b : row < 90
    · simpa only [pathCanonicalRow,a,b,Bool.false_eq_true,↓reduceIte,↓reduceDIte] using
        pathMasks_honest data context false ⟨row-26,by omega⟩
    · by_cases c : row < 154
      · simpa only [pathCanonicalRow,a,b,c,Bool.true_eq,↓reduceIte,↓reduceDIte] using
          pathMasks_honest data context true ⟨row-90,by omega⟩
      · by_cases d : row < 186
        · simp only [pathCanonicalRow,a,b,c,d,↓reduceIte,↓reduceDIte]
          apply zeroRow_honest frame ⟨454+row,by omega⟩
          have zero := natFrame_high_bit values (9 : Fin 15) 6 levelBound ⟨row-122,by omega⟩ (by dsimp only; omega)
          convert zero using 1
          congr 1
          exact Fin.ext (by dsimp only; omega)
        · by_cases e : row < 219
          · simpa only [pathCanonicalRow,a,b,c,d,e,↓reduceIte,↓reduceDIte] using
              pathLevel_honest data context contextBound ⟨row-186,by omega⟩
          · by_cases f : row < 245
            · simp only [pathCanonicalRow,a,b,c,d,e,f,↓reduceIte,↓reduceDIte]
              apply zeroRow_honest frame ⟨363+row,by omega⟩
              have zero := natFrame_high_bit values (9 : Fin 15) 6 levelBound ⟨row-213,by omega⟩ (by dsimp only; omega)
              convert zero using 1
              congr 1
              exact Fin.ext (by dsimp only; omega)
            · have selected := pathSelector_honest data context (⟨row-245,by omega⟩ : Fin 9)
              have index : 245+(row-245)=row := by omega
              simpa only [index] using selected

end RCSModel.XMSS.Production
