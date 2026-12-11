module

public import RCSModel.XMSS.PathStep

/-! The actual path-loop mask constraints select the correct ordered hash inputs. -/

set_option maxRecDepth 4096
@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

private theorem left_mask (a b : UInt64) (flag : Bool) :
    a ^^^ (if flag then a ^^^ b else 0) = if flag then b else a := by
  cases flag
  · simp
  · simp [← UInt64.xor_assoc]

private theorem right_mask (a b : UInt64) (flag : Bool) :
    b ^^^ (if flag then a ^^^ b else 0) = if flag then a else b := by
  cases flag
  · simp
  · change b ^^^ (a ^^^ b) = a
    rw [UInt64.xor_comm a b,← UInt64.xor_assoc]
    simp

/-- Every satisfying frame orders the two children according to the authenticated index bit. -/
theorem pathStep_swaps {program : CheckedProgram} (certificate : CertifiedPathStep program)
    (width : 9 ≤ bus) (ports : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : ((pathStep certificate.rows).toConcrete bus).toAbstract.relation ports) :
    ∃ sibling0 sibling1 : UInt64,
      let swap := (ports.receive 0 ⟨4,by omega⟩).toNat.testBit 0
      ports.send 0 ⟨5,by omega⟩ = (if swap then sibling0 else ports.receive 0 ⟨5,by omega⟩) ∧
      ports.send 0 ⟨6,by omega⟩ = (if swap then sibling1 else ports.receive 0 ⟨6,by omega⟩) ∧
      ports.send 0 ⟨7,by omega⟩ = (if swap then ports.receive 0 ⟨5,by omega⟩ else sibling0) ∧
      ports.send 0 ⟨8,by omega⟩ = (if swap then ports.receive 0 ⟨6,by omega⟩ else sibling1) := by
  obtain ⟨frame,holds,_,sent,received⟩ := valid
  change Frame 960 at frame
  let word (i : Fin 15) := packedFrame (frameWord (words := 15) frame i)
  have low := MaskSlice.word (component := pathStep certificate.rows) (⟨128,by change 128 < 960; decide⟩) (⟨3,by simp [pathStep]⟩) (⟨5,by simp [pathStep]⟩) (⟨7,by simp [pathStep]⟩) certificate.lowMask frame holds
  have high := MaskSlice.word (component := pathStep certificate.rows) (⟨128,by change 128 < 960; decide⟩) (⟨4,by simp [pathStep]⟩) (⟨6,by simp [pathStep]⟩) (⟨8,by simp [pathStep]⟩) certificate.highMask frame holds
  change word ⟨7,by decide⟩ =
    (if decide (frame ⟨128,by decide⟩ ≠ 0) then word ⟨3,by decide⟩ ^^^ word ⟨5,by decide⟩ else 0) at low
  change word ⟨8,by decide⟩ =
    (if decide (frame ⟨128,by decide⟩ ≠ 0) then word ⟨4,by decide⟩ ^^^ word ⟨6,by decide⟩ else 0) at high
  have incomingContext := congrFun received ((0 : Fin 1),⟨4,by omega⟩)
  have incoming0 := congrFun received ((0 : Fin 1),⟨5,by omega⟩)
  have incoming1 := congrFun received ((0 : Fin 1),⟨6,by omega⟩)
  change evalWord (bitRange 128 38) frame.toField = _ at incomingContext
  change evalWord (.witness 3) frame.toField = _ at incoming0
  change evalWord (.witness 4) frame.toField = _ at incoming1
  have context := word_to_F128_injective
    ((bitRange_sliceWord frame 128 38 (by decide) (by change 166 ≤ 960; decide)).symm.trans incomingContext)
  have input0 := word_to_F128_injective ((witness_port_evaluation (words := 15) frame (⟨3,by decide⟩ : Fin 15)).symm.trans incoming0)
  have input1 := word_to_F128_injective ((witness_port_evaluation (words := 15) frame (⟨4,by decide⟩ : Fin 15)).symm.trans incoming1)
  change word ⟨3,by decide⟩ = ports.receive 0 ⟨5,by omega⟩ at input0
  change word ⟨4,by decide⟩ = ports.receive 0 ⟨6,by omega⟩ at input1
  have swap : decide (frame ⟨128,by decide⟩ ≠ 0) = (ports.receive 0 ⟨4,by omega⟩).toNat.testBit 0 := by
    have bit := sliceWord_testBit frame 128 38 (by decide) (by change 166 ≤ 960; decide) ⟨0,by decide⟩
    rw [context] at bit
    exact bit.symm
  have outgoing0 := congrFun sent ((0 : Fin 2),⟨5,by omega⟩)
  have outgoing1 := congrFun sent ((0 : Fin 2),⟨6,by omega⟩)
  have outgoing2 := congrFun sent ((0 : Fin 2),⟨7,by omega⟩)
  have outgoing3 := congrFun sent ((0 : Fin 2),⟨8,by omega⟩)
  change evalWord (xorWords 3 7) frame.toField = _ at outgoing0
  change evalWord (xorWords 4 8) frame.toField = _ at outgoing1
  change evalWord (xorWords 5 7) frame.toField = _ at outgoing2
  change evalWord (xorWords 6 8) frame.toField = _ at outgoing3
  have output0 := word_to_F128_injective ((xor_word_port_evaluation (words := 15) frame (⟨3,by decide⟩ : Fin 15) (⟨7,by decide⟩ : Fin 15)).symm.trans outgoing0)
  have output1 := word_to_F128_injective ((xor_word_port_evaluation (words := 15) frame (⟨4,by decide⟩ : Fin 15) (⟨8,by decide⟩ : Fin 15)).symm.trans outgoing1)
  have output2 := word_to_F128_injective ((xor_word_port_evaluation (words := 15) frame (⟨5,by decide⟩ : Fin 15) (⟨7,by decide⟩ : Fin 15)).symm.trans outgoing2)
  have output3 := word_to_F128_injective ((xor_word_port_evaluation (words := 15) frame (⟨6,by decide⟩ : Fin 15) (⟨8,by decide⟩ : Fin 15)).symm.trans outgoing3)
  change word ⟨3,by decide⟩ ^^^ word ⟨7,by decide⟩ = ports.send 0 ⟨5,by omega⟩ at output0
  change word ⟨4,by decide⟩ ^^^ word ⟨8,by decide⟩ = ports.send 0 ⟨6,by omega⟩ at output1
  change word ⟨5,by decide⟩ ^^^ word ⟨7,by decide⟩ = ports.send 0 ⟨7,by omega⟩ at output2
  change word ⟨6,by decide⟩ ^^^ word ⟨8,by decide⟩ = ports.send 0 ⟨8,by omega⟩ at output3
  refine ⟨word ⟨5,by decide⟩,word ⟨6,by decide⟩,?_,?_,?_,?_⟩
  · rw [← output0,low,left_mask,swap,input0]
  · rw [← output1,high,left_mask,swap,input1]
  · rw [← output2,low,right_mask,swap,input0]
  · rw [← output3,high,right_mask,swap,input1]

end RCSModel.XMSS.Production
