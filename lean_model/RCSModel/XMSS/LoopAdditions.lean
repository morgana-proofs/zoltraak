module

public import RCSModel.XMSS.AddRows
public import RCSModel.XMSS.RangeRows

/-! Arithmetic slices in the actual batch, WOTS-block and path-loop components. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

def wordBitForm (start width i : Nat) : BitForm :=
  if i < width then ⟨false, #[start+i]⟩ else {}

def constantBitForm (value i : Nat) : BitForm := ⟨value.testBit i, #[]⟩

structure AddSlice (component : R1cs) (width : Nat) (af bf sf : Nat → BitForm) : Type where
  offset : Nat
  valid : ∀ row : Fin (width+1),
    (match component.boolean[offset+row.val]? with
    | none => false
    | some actual => sameRow actual (addRow width af bf sf row)) = true

/-- The checked sparse source slice establishes all generic carry-row equations. -/
theorem AddSlice.equations {component : R1cs} {width : Nat} {af bf sf : Nat → BitForm}
    (slice : AddSlice component width af bf sf)
    (frame : Frame (64*component.witnessWords))
    (holds : (component.toConcrete bus).boolean.Holds frame) :
    ∀ row : Fin (width+1),
      let forms := addRow width af bf sf row
      evalBitForm (forms.getD 0 {}) frame * evalBitForm (forms.getD 1 {}) frame =
        evalBitForm (forms.getD 2 {}) frame := by
  intro row
  have checked := slice.valid row
  cases lookup : component.boolean[slice.offset+row.val]? with
  | none => simp [lookup] at checked
  | some actual =>
    obtain ⟨bound, shape⟩ := Array.getElem_of_getElem? lookup
    apply sameRow_equation component ⟨slice.offset+row.val, bound⟩ _ _ frame holds
    change sameRow component.boolean[slice.offset+row.val] _ = true
    rw [shape]
    simpa [lookup] using checked

def checkAddSlice (component : R1cs) (offset width : Nat) (af bf sf : Nat → BitForm) :
    Except String (AddSlice component width af bf sf) :=
  if valid : ∀ row : Fin (width+1),
      (match component.boolean[offset+row.val]? with
      | none => false
      | some actual => sameRow actual (addRow width af bf sf row)) = true then
    .ok ⟨offset, valid⟩
  else .error "source addition slice does not match the certified carry equations"

def checksumPrevious (i : Fin 9) : Nat := if i.val = 0 then 384 else 1784+8*i.val

def checksumOffset (i : Fin 9) : Nat := if i.val < 8 then 202+9*i.val else 330

structure CertifiedLoopAdditions (program : CheckedProgram) : Type where
  batch : SourceComponent program 1
  wots : SourceComponent program 9
  path : SourceComponent program 11
  count : AddSlice batch.component 32 (wordBitForm 128 32) (constantBitForm 1) (wordBitForm 64 32)
  address : AddSlice batch.component 32 (wordBitForm 0 32) (constantBitForm 1) (wordBitForm 192 32)
  checksum : ∀ i : Fin 9, AddSlice wots.component 8
    (wordBitForm (checksumPrevious i) 8) (wordBitForm (576+2*i.val) 2)
    (wordBitForm (1792+8*i.val) 8)
  level : AddSlice path.component 32 (wordBitForm 161 5) (constantBitForm 1) (wordBitForm 576 32)
  batchWords : batch.component.witnessWords = 5
  wotsWords : wots.component.witnessWords = 55
  pathWords : path.component.witnessWords = 15
  remainingRange : ZeroSlice batch.component 160 32
  countRange : ZeroSlice batch.component 96 32
  inputChecksumRange : ZeroSlice wots.component 392 56
  outputChecksumRange : ZeroSlice wots.component 1864 56
  inputLevelRange : ZeroSlice path.component 166 26
  outputLevelRange : ZeroSlice path.component 582 26

def certifyLoopAdditions (program : CheckedProgram) : Except String (CertifiedLoopAdditions program) := do
  let batch ← sourceComponent program 1
  let wots ← sourceComponent program 9
  let path ← sourceComponent program 11
  let count ← checkAddSlice batch.component 64 32
    (wordBitForm 128 32) (constantBitForm 1) (wordBitForm 64 32)
  let address ← checkAddSlice batch.component 161 32
    (wordBitForm 0 32) (constantBitForm 1) (wordBitForm 192 32)
  let level ← checkAddSlice path.component 186 32
    (wordBitForm 161 5) (constantBitForm 1) (wordBitForm 576 32)
  -- A dependent traversal retains each index's typed operand descriptions.
  let checks : ∀ i : Fin 9, Except String (AddSlice wots.component 8
      (wordBitForm (checksumPrevious i) 8) (wordBitForm (576+2*i.val) 2)
      (wordBitForm (1792+8*i.val) 8)) := fun i =>
    checkAddSlice wots.component (checksumOffset i) 8
      (wordBitForm (checksumPrevious i) 8) (wordBitForm (576+2*i.val) 2)
      (wordBitForm (1792+8*i.val) 8)
  if valid : ∀ i : Fin 9, (checks i).isOk then
    let all := fun i => (checks i).toOption.get (by have h := valid i; cases lookup : checks i <;> simp_all [Except.isOk, Except.toBool, Except.toOption])
    if words : batch.component.witnessWords = 5 ∧ wots.component.witnessWords = 55 ∧
        path.component.witnessWords = 15 then
      return ⟨batch, wots, path, count, address, all, level, words.1, words.2.1, words.2.2,
        ← checkZeroSlice batch.component 0 160 32, ← checkZeroSlice batch.component 32 96 32,
        ← checkZeroSlice wots.component 146 392 56, ← checkZeroSlice wots.component 274 1864 56,
        ← checkZeroSlice path.component 0 166 26, ← checkZeroSlice path.component 219 582 26⟩
    else throw "XMSS loop frame dimensions changed"
  else throw "WOTS checksum addition slice changed"

private theorem evalConstant {wires} (value i : Nat) (frame : Frame wires) :
    evalBitForm (constantBitForm value i) frame = bitField (value.testBit i) := by
  dsimp only [constantBitForm, evalBitForm, BitForm.linear, BitForm.affineConstant, bitField]
  simp

/-- The actual batch row slice forces remaining+1=count, once its word bits are named. -/
theorem CertifiedLoopAdditions.count_sum {program : CheckedProgram}
    (certificate : CertifiedLoopAdditions program)
    (frame : Frame (64*certificate.batch.component.witnessWords))
    (holds : (certificate.batch.component.toConcrete bus).boolean.Holds frame)
    (remaining count : Nat)
    (remainingBits : ∀ i < 32, evalBitForm (wordBitForm 128 32 i) frame = bitField (remaining.testBit i))
    (countBits : ∀ i < 32, evalBitForm (wordBitForm 64 32 i) frame = bitField (count.testBit i))
    (remainingBound : remaining < 2^32) (countBound : count < 2^32) : remaining+1=count :=
  addRows_sum (by decide) _ _ _ frame remainingBits (fun i _ => evalConstant 1 i frame) countBits
    (certificate.count.equations frame holds) remainingBound (by decide) countBound

/-- Every one of the nine checksum-byte additions is ordinary no-overflow addition. -/
theorem CertifiedLoopAdditions.checksum_sum {program : CheckedProgram}
    (certificate : CertifiedLoopAdditions program) (ordinal : Fin 9)
    (frame : Frame (64*certificate.wots.component.witnessWords))
    (holds : (certificate.wots.component.toConcrete bus).boolean.Holds frame)
    (previous digit next : Nat)
    (previousBits : ∀ i < 8, evalBitForm (wordBitForm (checksumPrevious ordinal) 8 i) frame =
      bitField (previous.testBit i))
    (digitBits : ∀ i < 8, evalBitForm (wordBitForm (576+2*ordinal.val) 2 i) frame = bitField (digit.testBit i))
    (nextBits : ∀ i < 8, evalBitForm (wordBitForm (1792+8*ordinal.val) 8 i) frame = bitField (next.testBit i))
    (previousBound : previous < 2^8) (digitBound : digit < 2^8) (nextBound : next < 2^8) :
    previous+digit=next :=
  addRows_sum (by decide) _ _ _ frame previousBits digitBits nextBits
    ((certificate.checksum ordinal).equations frame holds) previousBound digitBound nextBound

/-- The actual path-loop arithmetic forces its level to advance exactly once. -/
theorem CertifiedLoopAdditions.level_sum {program : CheckedProgram}
    (certificate : CertifiedLoopAdditions program)
    (frame : Frame (64*certificate.path.component.witnessWords))
    (holds : (certificate.path.component.toConcrete bus).boolean.Holds frame)
    (level next : Nat)
    (levelBits : ∀ i < 32, evalBitForm (wordBitForm 161 5 i) frame = bitField (level.testBit i))
    (nextBits : ∀ i < 32, evalBitForm (wordBitForm 576 32 i) frame = bitField (next.testBit i))
    (levelBound : level < 2^32) (nextBound : next < 2^32) : level+1=next :=
  addRows_sum (by decide) _ _ _ frame levelBits (fun i _ => evalConstant 1 i frame) nextBits
    (certificate.level.equations frame holds) levelBound (by decide) nextBound

end RCSModel.XMSS.Production
