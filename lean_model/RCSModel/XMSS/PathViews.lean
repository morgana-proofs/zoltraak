module

public import RCSModel.XMSS.PathStep
public import RCSModel.XMSS.BitFormOps

/-! Machine-word formulas for the path-loop's compact contexts and hash headers. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

def advancePathContext (context level : BitVec 64) : BitVec 64 :=
  slice context 1 31 ^^^ (slice context 32 1 <<< 32) ^^^ (slice level 0 6 <<< 33)

def pathHashHeader (context level : BitVec 64) : BitVec 64 :=
  slice context 1 31 ^^^ (slice context 32 1 <<< 37) ^^^ (3 <<< 38) ^^^ (slice level 0 6 <<< 32)

theorem path_context_view (frame : Frame 960) :
    (affineWord (Array.ofFn pathContextForms) frame).toBitVec =
      advancePathContext (sliceWord frame 128 38).toBitVec (sliceWord frame 576 6).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  rw [affineWord_getLsbD (Array.ofFn pathContextForms) frame (by simp) ⟨i,bound⟩]
  interval_cases i <;>
    simp (disch := omega) [advancePathContext,slice,pathContextForms,sliceWord_getElem,
      evalBitForm_single,evalBitForm_constant]

theorem path_header_view (frame : Frame 960) :
    (affineWord (Array.ofFn pathHeaderForms) frame).toBitVec =
      pathHashHeader (sliceWord frame 128 38).toBitVec (sliceWord frame 576 6).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  rw [affineWord_getLsbD (Array.ofFn pathHeaderForms) frame (by simp) ⟨i,bound⟩]
  interval_cases i <;>
    simp (disch := omega) [pathHashHeader,slice,pathHeaderForms,sliceWord_getElem,
      evalBitForm_single,evalBitForm_pair,evalBitForm_constant,zero_add]

theorem advancePathContext_level (context level : BitVec 64) :
    slice (advancePathContext context level) 33 6 = slice level 0 6 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  interval_cases i <;> simp [slice,advancePathContext]

theorem advancePathContext_index (context level : BitVec 64) :
    slice (advancePathContext context level) 0 32 = slice context 1 31 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  interval_cases i <;> simp [slice,advancePathContext]

/-- The unused layer bit is preserved; the single-tree entry sets it to zero. -/
theorem advancePathContext_layer (context level : BitVec 64) :
    slice (advancePathContext context level) 32 1 = slice context 32 1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  interval_cases i <;> simp [slice,advancePathContext]

/-- The short adapter expands the path header to the node hash domain. The
layer term disappears for the deployed single-tree program's zero layer. -/
theorem path_address (context level : BitVec 64) :
    shortAddress (pathHashHeader context level) =
      slice context 1 31 ^^^ (slice context 32 1 <<< 37) ^^^
        (slice level 0 6 <<< 32) ^^^ (3 <<< 56) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  interval_cases i <;>
    simp [shortAddress,pathHashHeader,slice,Bool.xor_comm]

end RCSModel.XMSS.Production
