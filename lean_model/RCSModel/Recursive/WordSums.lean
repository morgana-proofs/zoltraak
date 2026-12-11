module

public import RCSModel.XMSS.AffineWordPorts
public import RCSModel.Recursive.ComponentsMaskData

/-! A column-wise XOR of any finite list of 64-bit frame words is their
sum in the extension field. This applies to mixed Boolean/native frames. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

def xorFrameWords (columns : List Nat) : PortWord :=
  .affine (Array.ofFn fun j : Fin 64 ↦ ⟨false,(columns.map fun i ↦ 64*i+j.val).toArray⟩)

theorem xorFrameWords_value {words : Nat} (frame : Frame (64*words)) (columns : List (Fin words)) :
    evalWord (xorFrameWords (columns.map Fin.val)) frame.toField =
      (columns.map (fun i ↦ readNative 0 (wordsOfFrame frame) i.val)).sum := by
  have column (i : Fin words) : readNative 0 (wordsOfFrame frame) i.val =
      ∑ j : Fin 64, basis j.val * embedF2 (frame ⟨64*i.val+j.val,by omega⟩) := by
    rw [← witnessWord_nativeRead,witness_port_evaluation frame i,packedFrame_projection]
    apply Finset.sum_congr rfl
    intro j _
    simp [frameWord,frame_embed]
  rw [xorFrameWords,affine_port_evaluation]
  rw [← List.mapIdx_eq_zipIdx_map (f := fun bit form ↦ basis bit * embedF2 (evalBitForm form frame))]
  rw [Array.toList_ofFn,mapIdx_ofFn,List.sum_ofFn]
  have bits (j : Fin 64) :
      evalBitForm ⟨false,((columns.map Fin.val).map fun i ↦ 64*i+j.val).toArray⟩ frame =
        (columns.map fun i ↦ frame ⟨64*i.val+j.val,by omega⟩).sum := by
    let indices := columns.map fun i : Fin words ↦ (⟨64*i.val+j.val,by omega⟩ : Fin (64*words))
    simpa [indices,List.map_map,Function.comp_def] using evalBitForm_terms indices frame false
  simp_rw [bits]
  clear bits
  induction columns with
  | nil => simp
  | cons i cols ih =>
    simp only [List.map_cons,List.sum_cons,map_add,mul_add,Finset.sum_add_distrib]
    rw [column,ih]

/-- The two limbs of a field element can both be laid out as XORs of the
same list of field elements. Each base word index has room for its high limb. -/
theorem xor_port_pair {words : Nat} (frame : Frame (64*words)) (m : Message bus)
    (desc : Array PortWord) (atWord : Nat) (fits : atWord+1 < bus) (cols : List (Fin (words-1)))
    (bindings : ∀ j : Fin bus, evalWord (desc.getD j.val (.constant 0)) frame.toField = word_to_F128 (m j))
    (shape : ∀ j : Fin 2, desc.getD (atWord+j.val) (.constant 0) = xorFrameWords (cols.map (fun c ↦ c.val+j.val))) :
    word_to_F128 (m ⟨atWord,by omega⟩) + LeanVM.Parameters.y * word_to_F128 (m ⟨atWord+1,fits⟩) =
      (cols.map fun c ↦ readNative 0 (wordsOfFrame frame) c.val +
        LeanVM.Parameters.y * readNative 0 (wordsOfFrame frame) (c.val+1)).sum := by
  have limb (j : Fin 2) : word_to_F128 (m ⟨atWord+j.val,by omega⟩) =
      (cols.map fun c ↦ readNative 0 (wordsOfFrame frame) (c.val+j.val)).sum := by
    let indices := cols.map fun c ↦ (⟨c.val+j.val,by omega⟩ : Fin words)
    have h := bindings ⟨atWord+j.val,by omega⟩
    simp only [Fin.val_mk,shape] at h
    have rhs := xorFrameWords_value frame indices
    simp only [indices,List.map_map,Function.comp_def,Fin.val_mk] at rhs
    exact h.symm.trans rhs
  have lo := limb 0
  have hi := limb 1
  simp only [Fin.val_zero,Nat.add_zero] at lo
  simp only [Fin.val_one] at hi
  rw [lo,hi]
  clear lo hi limb shape
  induction cols with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons,mul_add]
    rw [← ih]
    ring

end RCSModel.Recursive.Components
