module

public import RCSModel.XMSS.PathAssignment

/-! Completeness of the small Boolean selector at the end of a path frame. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

theorem pathSelector_honest (data : Fin 15 → Nat) (context : Nat) (row : Fin 9) :
    RowSatisfied (natFrame (pathValues data context)) (pathCanonicalRow (245+row.val)) := by
  let frame := natFrame (pathValues data context)
  have term (column : Fin 960) (value : Bool) :
      evalBitForm ⟨value,#[column.val]⟩ frame = frame column + if value then 1 else 0 :=
    singleton_eval column frame value
  have flagTerm (value : Bool) : evalBitForm ⟨value,#[581]⟩ frame =
      bitField ((context/2^33+1).testBit 5) + if value then 1 else 0 := by
    rw [term ⟨581,by decide⟩ value]
    rfl
  have auxTerm (i : Fin 4) : evalBitForm ⟨false,#[896+i.val]⟩ frame =
      bitField ((if (context/2^33+1).testBit 5 then 12 else 3).testBit i.val) := by
    rw [term ⟨896+i.val,by omega⟩ false]
    change natFrame (pathValues data context) ⟨896+i.val,by omega⟩ + 0 = _
    have bit := natFrame_bit (pathValues data context) (⟨14,by decide⟩ : Fin 15) ⟨i.val,by omega⟩
    change natFrame (pathValues data context) ⟨896+i.val,by omega⟩ = _ at bit
    rw [bit,add_zero]
    rfl
  have aux0 := auxTerm (0 : Fin 4)
  have aux1 := auxTerm (1 : Fin 4)
  have aux2 := auxTerm (2 : Fin 4)
  have aux3 := auxTerm (3 : Fin 4)
  change evalBitForm ⟨false,#[896]⟩ frame =
    bitField ((if (context/2^33+1).testBit 5 then 12 else 3).testBit 0) at aux0
  change evalBitForm ⟨false,#[897]⟩ frame =
    bitField ((if (context/2^33+1).testBit 5 then 12 else 3).testBit 1) at aux1
  change evalBitForm ⟨false,#[898]⟩ frame =
    bitField ((if (context/2^33+1).testBit 5 then 12 else 3).testBit 2) at aux2
  change evalBitForm ⟨false,#[899]⟩ frame =
    bitField ((if (context/2^33+1).testBit 5 then 12 else 3).testBit 3) at aux3
  fin_cases row <;>
    norm_num [pathCanonicalRow,RowSatisfied] <;>
    change evalBitForm _ frame * evalBitForm _ frame = evalBitForm _ frame <;>
    simp only [flagTerm,aux0,aux1,aux2,aux3,evalBitForm_constant] <;>
    cases flag : (context/2^33+1).testBit 5 <;>
    norm_num [bitField] <;> decide

end RCSModel.XMSS.Production
