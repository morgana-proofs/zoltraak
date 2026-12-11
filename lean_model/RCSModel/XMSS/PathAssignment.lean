module

public import RCSModel.XMSS.PathStep
public import RCSModel.XMSS.HonestBatch
public import RCSModel.XMSS.BitFormOps

/-! Word assignment used to construct honest path visits. All unmodified words
are inputs or child results; only the swap masks, level and selector are derived. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

def pathValues (data : Fin 15 → Nat) (context : Nat) : Fin 15 → Nat := fun i =>
  if i.val = 2 then context
  else if i.val = 7 then if context.testBit 0 then data 3 ^^^ data 5 else 0
  else if i.val = 8 then if context.testBit 0 then data 4 ^^^ data 6 else 0
  else if i.val = 9 then context/2^33+1
  else if i.val = 14 then if (context/2^33+1).testBit 5 then 12 else 3
  else data i

/-- A generic zero row is satisfied when its honest input bit is zero. -/
theorem zeroRow_honest {wires} (frame : Frame wires) (column : Fin wires)
    (zero : frame column = 0) : RowSatisfied frame (zeroRow column.val) := by
  change evalBitForm {} frame * evalBitForm {} frame = evalBitForm ⟨false,#[column.val]⟩ frame
  rw [evalBitForm_zero,zero_mul,evalBitForm_single frame column.val column.isLt false,zero]
  simp

/-- The two mask assignments satisfy all128 actual bit products. -/
theorem pathMasks_honest (data : Fin 15 → Nat) (context : Nat) (high : Bool) (i : Fin 64) :
    RowSatisfied (natFrame (pathValues data context))
      (maskRow 128 (if high then 256 else 192) (if high then 384 else 320)
        (if high then 512 else 448) i) := by
  let values := pathValues data context
  let frame := natFrame values
  have bit (word : Fin 15) (j : Fin 64) := natFrame_bit values word j
  have flag : frame ⟨128,by decide⟩ = bitField (context.testBit 0) := by
    simpa [frame,values,pathValues] using bit (2 : Fin 15) (0 : Fin 64)
  cases high <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
    change evalBitForm ⟨false,#[128]⟩ frame *
      evalBitForm ⟨false,#[_,_]⟩ frame = evalBitForm ⟨false,#[ _ ]⟩ frame
  all_goals
    rw [evalBitForm_single frame 128 (by decide) false,
      evalBitForm_pair frame _ _ (by have := i.isLt; omega) (by have := i.isLt; omega) false,
      evalBitForm_single frame _ (by have := i.isLt; omega) false]
    simp only [Bool.false_eq_true,↓reduceIte,add_zero,flag]
  · have left := bit (3 : Fin 15) i
    have right := bit (5 : Fin 15) i
    have out := bit (7 : Fin 15) i
    change frame ⟨192+i.val,by omega⟩ = bitField ((data 3).testBit i.val) at left
    change frame ⟨320+i.val,by omega⟩ = bitField ((data 5).testBit i.val) at right
    change frame ⟨448+i.val,by omega⟩ =
      bitField ((if context.testBit 0 then data 3 ^^^ data 5 else 0).testBit i.val) at out
    rw [left,right,out,← bitField_xor,← bitField_and]
    cases flag : context.testBit 0 <;> simp [Nat.testBit_xor,bitField]
  · have left := bit (4 : Fin 15) i
    have right := bit (6 : Fin 15) i
    have out := bit (8 : Fin 15) i
    change frame ⟨256+i.val,by omega⟩ = bitField ((data 4).testBit i.val) at left
    change frame ⟨384+i.val,by omega⟩ = bitField ((data 6).testBit i.val) at right
    change frame ⟨512+i.val,by omega⟩ =
      bitField ((if context.testBit 0 then data 4 ^^^ data 6 else 0).testBit i.val) at out
    rw [left,right,out,← bitField_xor,← bitField_and]
    cases flag : context.testBit 0 <;> simp [Nat.testBit_xor,bitField]

end RCSModel.XMSS.Production
