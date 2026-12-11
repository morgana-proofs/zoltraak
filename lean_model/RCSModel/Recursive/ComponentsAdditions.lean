module

public import RCSModel.Recursive.ComponentsRules
public import RCSModel.XMSS.LoopAdditions

/-! Typed sparse carry-row certificates for every partition increment and
range equation. The checks include cancellations in the optimized source rows. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production
open RCSModel.XMSS

structure CertifiedAdditions : Type where
  single : AddSlice single 32 (wordBitForm 64 32) (constantBitForm 1) (wordBitForm 512 32)
  two : AddSlice child 32 (wordBitForm 64 32) (constantBitForm 2) (wordBitForm 768 32)
  finish : AddSlice child 32 (wordBitForm 768 32) (wordBitForm 576 32) (wordBitForm 512 32)
  total : AddSlice child 32 (wordBitForm 512 32) (wordBitForm 640 32) (wordBitForm 0 32)
  outside : AddSlice child 32 (wordBitForm 64 32) (wordBitForm 640 32) (wordBitForm 832 32)
  other : AddSlice child 32 (wordBitForm 704 32) (constantBitForm 1) (wordBitForm 832 32)
  ordinal : AddSlice child 32 (wordBitForm 128 32) (constantBitForm 1) (wordBitForm 896 32)

def certifyAdditions : Except String CertifiedAdditions := do
  return ⟨
    ← checkAddSlice single 64 32 (wordBitForm 64 32) (constantBitForm 1) (wordBitForm 512 32),
    ← checkAddSlice child 64 32 (wordBitForm 64 32) (constantBitForm 2) (wordBitForm 768 32),
    ← checkAddSlice child 161 32 (wordBitForm 768 32) (wordBitForm 576 32) (wordBitForm 512 32),
    ← checkAddSlice child 258 32 (wordBitForm 512 32) (wordBitForm 640 32) (wordBitForm 0 32),
    ← checkAddSlice child 323 32 (wordBitForm 64 32) (wordBitForm 640 32) (wordBitForm 832 32),
    ← checkAddSlice child 388 32 (wordBitForm 704 32) (constantBitForm 1) (wordBitForm 832 32),
    ← checkAddSlice child 485 32 (wordBitForm 128 32) (constantBitForm 1) (wordBitForm 896 32)⟩

/-- The actual singleton carry equations imply the intended increment once
its operand-bit interpretation has been connected to the public cursor. -/
theorem single_increment (checked : CertifiedAdditions) (frame : Frame (64*9))
    (holds : (single.toConcrete bus).boolean.Holds frame) (start next : Nat)
    (startBound : start < 2^32) (nextBound : next < 2^32)
    (startBits : ∀ i < 32, evalBitForm (wordBitForm 64 32 i) frame = bitField (start.testBit i))
    (oneBits : ∀ i < 32, evalBitForm (constantBitForm 1 i) frame = bitField ((1 : Nat).testBit i))
    (nextBits : ∀ i < 32, evalBitForm (wordBitForm 512 32 i) frame = bitField (next.testBit i)) :
    start+1 = next :=
  addRows_sum (by decide) _ _ _ frame startBits oneBits nextBits
    (checked.single.equations frame holds) startBound (by decide) nextBound

end RCSModel.Recursive.Components
