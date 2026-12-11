module

public import RCSModel.Recursive.ComponentsHeaderBlock
public import RCSModel.XMSS.BitFormOps
public import RCSModel.XMSS.WordSlices

/-! Word-level meaning of the actual header block's permutation inputs. -/
@[expose] public section
set_option maxRecDepth 4096
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

private abbrev BlockFrame := Frame (64*108)
private abbrev physical (frame : BlockFrame) (i : Fin 108) := packedFrame (frameWord frame i)

private theorem last_word (frame : BlockFrame) :
    affineWord headerLastForms frame = physical frame 18 ^^^ physical frame 61 ^^^
      (if frame 0 ≠ 0 then 2^63 else 0) := by
  have triple : evalBitForm ⟨false,#[0,1215,3967]⟩ frame = frame 0 + frame 1215 + frame 3967 := by
    simpa [add_assoc] using evalBitForm_terms [(0 : Fin (64*108)),1215,3967] frame false
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  rw [affineWord_getLsbD headerLastForms frame (by simp [headerLastForms]) ⟨i,inside⟩]
  have high : ((2^63 : UInt64).toBitVec).getLsbD i = decide (63 = i) := by
    change (BitVec.twoPow 64 63).getLsbD i = _
    simp [BitVec.getLsbD_twoPow]
  have highBit : (2#64 ^ 63)[i] = decide (63 = i) := high
  have zeroParity (a b : ZMod 2) : decide (a+b=0) = (!decide (a=0) != decide (b=0)) := by
    revert a b
    decide
  have oneParity (f a b : ZMod 2) (live : f ≠ 0) :
      decide (f+a+b=0) = (!decide (a=0) != (decide (b=0) != true)) := by
    revert f a b
    decide
  simp only [UInt64.toBitVec_xor,BitVec.getLsbD_xor,physical,frameWord_getLsbD _ _ i inside]
  by_cases last : i = 63
  · subst i
    by_cases flag : frame 0 = 0 <;>
      simp [headerLastForms,triple,flag,nonzero_add,Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm] <;>
      first | exact zeroParity _ _ | exact oneParity _ _ _ flag
  · by_cases flag : frame 0 = 0 <;>
      simp (disch := omega) [headerLastForms,inside,last,flag,highBit,Ne.symm last,evalBitForm_pair,
        nonzero_add] <;> exact zeroParity _ _

/-- Apply the sponge XOR, including the last-block flag only at the rate's
last bit. The eight capacity lanes bypass the rate XOR. -/
def appliedLane (old : Fin 25 → UInt64) (rate : Fin 17 → UInt64) (last : Bool) (i : Fin 25) : UInt64 :=
  if h : i.val < 17 then old i ^^^ rate ⟨i.val,h⟩ ^^^ (if i.val=16 ∧ last=true then 2^63 else 0)
  else old i

private theorem block_lane_value (frame : BlockFrame) (i : Fin 25) :
    evalWord (headerBlockLane i) frame.toField = word_to_F128 (appliedLane
      (fun j ↦ physical frame ⟨2+j.val,by omega⟩) (fun j ↦ physical frame ⟨45+j.val,by omega⟩)
      (decide (frame 0 ≠ 0)) i) := by
  by_cases early : i.val < 16
  · simp only [headerBlockLane,ite_eq_left early,appliedLane,dite_eq_left (show i.val<17 by omega),
      show ¬(i.val=16) by omega,false_and,ite_false,UInt64.xor_zero]
    exact xor_word_port_evaluation frame ⟨2+i.val,by omega⟩ ⟨45+i.val,by omega⟩
  by_cases last : i.val = 16
  · have index : i = (16 : Fin 25) := Fin.ext last
    subst i
    have word := (affine_port_word headerLastForms frame (by simp [headerLastForms])).trans
      (congrArg word_to_F128 (last_word frame))
    simpa [headerBlockLane,appliedLane] using word
  · simp only [headerBlockLane,ite_eq_right early,ite_eq_right last,appliedLane,
      dite_eq_right (show ¬i.val<17 by omega)]
    exact witness_port_evaluation frame ⟨2+i.val,by omega⟩

private theorem descriptor_input (i : Fin 25) :
    headerBlock.sends[0].getD (2+i.val) (.constant 0) = headerBlockLane i := by
  simp (disch := omega) [headerBlock,Array.getD,Array.getElem_append,Array.getElem_ofFn,
    show ¬2+i.val≤1 by omega,show 2+i.val<52 by omega,show 2+i.val<27 by omega]

private theorem descriptor_old (i : Fin 25) :
    headerBlock.receives[0].getD (4+i.val) (.constant 0) = .witness (2+i.val) := by
  simp (disch := omega) [headerBlock,Array.getD,Array.getElem_append,Array.getElem_ofFn,
    show ¬4+i.val≤3 by omega,show 4+i.val<29 by omega]

private theorem descriptor_rate (i : Fin 17) :
    headerBlock.receives[(blockWordSlot i).val].getD 4 (.constant 0) = .witness (45+i.val) := by
  simp (disch := omega) [headerBlock,headerBlockWord,blockWordSlot,Array.getD,Array.getElem_append,Array.getElem_ofFn,
    show ¬1+i.val<1 by omega]

/-- Every Keccak call of component 43 is bound to the 25 previous-state lanes
and the 17 actual WORD receipts from that same visit. -/
theorem header_block_inputs (width : 52 ≤ bus)
    (p : AbstractPermCS.Ports (Message bus) 2 18)
    (valid : (headerBlock.toConcrete bus).toAbstract.relation p) :
    ∃ last : Bool, p.send 1 ⟨2,by omega⟩ = (if last then 1 else 0) ∧
      ∀ i : Fin 25, p.send 0 ⟨2+i.val,by omega⟩ = appliedLane
        (fun j ↦ p.receive 0 ⟨4+j.val,by omega⟩) (fun j ↦ p.receive (blockWordSlot j) ⟨4,by omega⟩) last i := by
  obtain ⟨frame,sent,received⟩ := boolean_port_bindings headerBlock p valid
  change BlockFrame at frame
  have old (j : Fin 25) : p.receive 0 ⟨4+j.val,by omega⟩ = physical frame ⟨2+j.val,by omega⟩ := by
    have eq := received (0 : Fin 18) ⟨4+j.val,by omega⟩
    simp only [Fin.val_zero] at eq
    rw [descriptor_old] at eq
    exact word_to_F128_injective (eq.symm.trans (witness_port_evaluation frame ⟨2+j.val,by omega⟩))
  have rate (j : Fin 17) : p.receive (blockWordSlot j) ⟨4,by omega⟩ = physical frame ⟨45+j.val,by omega⟩ := by
    have eq := received (blockWordSlot j) ⟨4,by omega⟩
    rw [descriptor_rate] at eq
    exact word_to_F128_injective (eq.symm.trans (witness_port_evaluation frame ⟨45+j.val,by omega⟩))
  refine ⟨decide (frame 0 ≠ 0),?_,?_⟩
  · have eq := sent (1 : Fin 2) ⟨2,by omega⟩
    have shape : headerBlock.sends[1].getD 2 (.constant 0) = bitRange 0 1 := by
      simp [headerBlock,Array.getD_eq_getD_getElem?,Array.getElem?_append]
    change evalWord (headerBlock.sends[1].getD 2 (.constant 0)) frame.toField = _ at eq
    rw [shape] at eq
    rw [bitRange_sliceWord frame 0 1 (by decide) (by decide)] at eq
    rw [← word_to_F128_injective eq]
    have test := sliceWord_testBit frame 0 1 (by decide) (by decide) (0 : Fin 1)
    have bounded := sliceWord_bound frame 0 1 (by decide)
    have small : (sliceWord frame 0 1).toNat = 0 ∨ (sliceWord frame 0 1).toNat = 1 := by omega
    apply UInt64.toNat_inj.mp
    rcases small with h | h <;> by_cases z : frame 0 = 0 <;> simp [h,z] at test ⊢
  · intro i
    have eq := sent (0 : Fin 2) ⟨2+i.val,by omega⟩
    simp only [Fin.val_zero] at eq
    rw [descriptor_input] at eq
    simp_rw [old,rate]
    exact word_to_F128_injective (eq.symm.trans (block_lane_value frame i))

end RCSModel.Recursive.Components
