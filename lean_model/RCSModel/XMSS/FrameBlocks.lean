module

public import RCSModel.XMSS.WordSlices
public import RCSModel.XMSS.BitFormOps

/-! Bounded bit-vector views of contiguous ranges in an arbitrary Boolean frame. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

def blockBits {wires} (frame : Frame wires) (start size : Nat) (bounded : start+size ≤ wires) : BitVec size :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin size =>
    decide (frame ⟨start+i.val,by omega⟩ ≠ 0))).setWidth size

theorem blockBits_bit {wires} (frame : Frame wires) (start size : Nat)
    (bounded : start+size ≤ wires) (i : Nat) (inside : i < size) :
    (blockBits frame start size bounded).getLsbD i = decide (frame ⟨start+i,by omega⟩ ≠ 0) := by
  rw [blockBits,BitVec.getLsbD_setWidth,BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  simp only [inside,↓reduceDIte,Option.getD_some,decide_true,Bool.true_and]

/-- Two consecutive physical words form the usual little-endian128-bit value. -/
theorem blockBits_pair {words} (frame : Frame (64*words)) (left right : Fin words)
    (adjacent : right.val=left.val+1) :
    blockBits frame (64*left.val) 128 (by omega) =
      (packedFrame (frameWord frame right)).toBitVec ++ (packedFrame (frameWord frame left)).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit bound
  rw [blockBits_bit frame (64*left.val) 128 _ bit bound,BitVec.getLsbD_append]
  by_cases low : bit < 64
  · rw [if_pos low,frameWord_getLsbD frame left bit low]
  · rw [if_neg low,frameWord_getLsbD frame right (bit-64) (by omega)]
    apply congrArg (fun column => decide (frame column ≠ 0))
    exact Fin.ext (by dsimp only; omega)

end RCSModel.XMSS.Production
