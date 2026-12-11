module

public import RCSModel.Recursive.ComponentsHeaderRows
public import RCSModel.XMSS.RangeRows

/-! Checked equations for the child-header row cursor: section ROWS, a 16-bit
row shift, nine current-row offsets, and the next-row boundary. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

def headerRowsSection : Nat := 4*2^48
def shift16Basis (i : Fin 64) : Nat := if i.val < 48 then 2^(16+i.val) else 27*2^(i.val-48)
def headerCursorForm (word output offset : Nat) : NativeForm :=
  { constant := (headerRowsSection+offset,0), terms :=
      (Array.ofFn fun i : Fin 64 => (64*word+i.val,(shift16Basis i,0))) ++ #[(126+output,(1,0))] }

structure CertifiedHeaderCursors (program : CheckedProgram) where
  header : CertifiedHeaderRows program
  prefixWords : header.source.component.bitWords = 2
  words : 21 ≤ header.source.component.witnessWords
  oldRange : ZeroSlice header.source.component 32 32
  nextRange : ZeroSlice header.source.component 96 32
  increment : AddSlice header.source.component 32 (wordBitForm 0 32) (constantBitForm 1) (wordBitForm 64 32)
  next : NativeRule header.source.component {} {} (headerCursorForm 1 11 0)
  current : ∀ i : Fin 9, NativeRule header.source.component {} {} (headerCursorForm 0 (12+i.val) i.val)

def valueOfSuccessfulCheck {α : Type} (result : Except String α) (ok : result.isOk) : α := by
  cases result with
  | ok value => exact value
  | error reason => cases ok

def certifyHeaderCursors (program : CheckedProgram) : Except String (CertifiedHeaderCursors program) := do
  let header ← certifyHeaderRows program
  if prefixWords : header.source.component.bitWords = 2 then
    if words : 21 ≤ header.source.component.witnessWords then
      let oldRange ← checkZeroSlice header.source.component 0 32 32
      let nextRange ← checkZeroSlice header.source.component 32 96 32
      let increment ← checkAddSlice header.source.component 64 32 (wordBitForm 0 32) (constantBitForm 1) (wordBitForm 64 32)
      let next ← checkNativeRule header.source.component 0 {} {} (headerCursorForm 1 11 0)
      let checks := fun i : Fin 9 => checkNativeRule header.source.component (1+i.val) {} {} (headerCursorForm 0 (12+i.val) i.val)
      if valid : ∀ i, (checks i).isOk then
        let current := fun i => valueOfSuccessfulCheck (checks i) (valid i)
        return ⟨header,prefixWords,words,oldRange,nextRange,increment,next,current⟩
      else throw "current child-header row cursor equations changed"
    else throw "child-header cursor witness is too short"
  else throw "child-header cursor mixed prefix changed"

theorem readNative_physical_word {words} (w : Fin words → UInt64) (prefixWords physical : Nat)
    (native : prefixWords ≤ physical) :
    readNative prefixWords w (64*prefixWords+physical-prefixWords) = readNative 0 w physical := by
  have notBit : ¬64*prefixWords+physical-prefixWords < 64*prefixWords := by omega
  have index : prefixWords+(64*prefixWords+physical-prefixWords)-64*prefixWords = physical := by omega
  simp only [readNative,notBit,ite_false,index,Nat.mul_zero,Nat.not_lt_zero,Nat.zero_add,Nat.sub_zero]

theorem readNative_frame_bit {words} (frame : Frame (64*words)) (prefixWords bit : Nat)
    (inPrefix : bit < 64*prefixWords) (inside : bit < 64*words) :
    readNative prefixWords (wordsOfFrame frame) bit = frame.toField ⟨bit,inside⟩ := by
  rw [readNative,if_pos inPrefix]
  change (frameOfWords (wordsOfFrame frame)).toField ⟨bit,inside⟩ = _
  rw [frameOfWords_wordsOfFrame]

end RCSModel.Recursive.Components
