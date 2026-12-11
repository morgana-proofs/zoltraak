module

public import RCSModel.XMSS.Chains
public import RCSModel.XMSS.BitFormOps
public import RCSModel.XMSS.WordSlices

/-! Machine-word semantics of the header and successor context in the three
Winternitz chain steps, read from an arbitrary satisfying frame. -/
@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

def advanceChainContext (position : Fin 3) (context : BitVec 64) : BitVec 64 :=
  slice context 0 39 ^^^ (BitVec.ofNat 64 (position.val+1) <<< 39)

theorem chain_header_view (frame : Frame 576) :
    (affineWord (Array.ofFn chainHeaderForm) frame).toBitVec =
      chainHeader (sliceWord frame 128 41).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  rw [affineWord_getLsbD (Array.ofFn chainHeaderForm) frame (by simp) ⟨i,bound⟩]
  interval_cases i <;> simp (disch := omega) [chainHeader,slice,chainHeaderForm,sliceWord_getElem,
    evalBitForm_single,evalBitForm_constant]

theorem chain_successor_view (frame : Frame 576) (position : Fin 3) :
    (affineWord (Array.ofFn (nextChainForm position)) frame).toBitVec =
      advanceChainContext position (sliceWord frame 128 41).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  rw [affineWord_getLsbD (Array.ofFn (nextChainForm position)) frame (by fin_cases position <;> decide) ⟨i,bound⟩]
  fin_cases position <;> interval_cases i <;> simp (disch := omega) [advanceChainContext,slice,
    nextChainForm,sliceWord_getElem,evalBitForm_single,evalBitForm_constant]

theorem chainStep_context (position : Fin 3) (fits : 5 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : ((chainStep position).toConcrete bus).toAbstract.relation ports) :
    (ports.send 0 ⟨4,by omega⟩).toBitVec = chainHeader (ports.receive 0 ⟨4,by omega⟩).toBitVec ∧
    (ports.send 1 ⟨4,by omega⟩).toBitVec = advanceChainContext position (ports.receive 0 ⟨4,by omega⟩).toBitVec := by
  obtain ⟨frame,_,_,send,receive⟩ := valid
  change Frame 576 at frame
  have ctx := congrFun receive ((0 : Fin 1),⟨4,by omega⟩)
  have hdr := congrFun send ((0 : Fin 2),⟨4,by omega⟩)
  have next := congrFun send ((1 : Fin 2),⟨4,by omega⟩)
  change evalWord (bitRange 128 41) frame.toField = _ at ctx
  change evalWord (.affine (Array.ofFn chainHeaderForm)) frame.toField = _ at hdr
  change evalWord (.affine (Array.ofFn (nextChainForm position))) frame.toField = _ at next
  have hc := word_to_F128_injective ((bitRange_sliceWord frame 128 41 (by decide) (by decide)).symm.trans ctx)
  have hh := word_to_F128_injective ((affine_port_word (Array.ofFn chainHeaderForm) frame (by simp)).symm.trans hdr)
  have hn := word_to_F128_injective
    ((affine_port_word (Array.ofFn (nextChainForm position)) frame (by fin_cases position <;> decide)).symm.trans next)
  rw [← hc,← hh,← hn]
  exact ⟨chain_header_view frame,chain_successor_view frame position⟩

theorem advanceChainContext_of_parts (key : BitVec 32) (ordinal : BitVec 6) (old : BitVec 2)
    (position : Fin 3) : advanceChainContext position (chainContext key ordinal old) =
      chainContext key ordinal (BitVec.ofNat 2 (position.val + 1)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  fin_cases position <;> interval_cases i <;> simp [advanceChainContext,chainContext,slice]

end RCSModel.XMSS.Production
end
