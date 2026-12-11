module

public import RCSModel.XMSS.WordPorts
public import RCSModel.XMSS.Sponges
public import RCSModel.Recursive.ComponentsAffine

/-! Actual machine-word semantics of arbitrary bounded affine-bit port descriptions. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

/-- A two-source Boolean word map is the ordinary bitwise XOR of the physical words. -/
theorem xor_word_port_evaluation {words : Nat} (frame : Frame (64*words))
    (left right : Fin words) :
    evalWord (xorWords left.val right.val) frame.toField =
      word_to_F128 (packedFrame (frameWord frame left) ^^^ packedFrame (frameWord frame right)) := by
  rw [word_xor,packedFrame_projection,packedFrame_projection,← Finset.sum_add_distrib]
  rw [xorWords,affine_port_evaluation]
  rw [← List.mapIdx_eq_zipIdx_map (f := fun bit form => basis bit * embedF2 (evalBitForm form frame))]
  rw [Array.toList_ofFn,mapIdx_ofFn,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  have lhs : evalBitForm ⟨false,#[64*left.val+i.val,64*right.val+i.val]⟩ frame =
      frame ⟨64*left.val+i.val,by omega⟩ + frame ⟨64*right.val+i.val,by omega⟩ := by
    simpa using evalBitForm_terms
      [⟨64*left.val+i.val,by omega⟩,⟨64*right.val+i.val,by omega⟩] frame false
  rw [lhs,map_add,mul_add]
  simp [frameWord,frame_embed]

end RCSModel.XMSS.Production
