module

public import RCSModel.Recursive.ComponentsMasks

/-! Disabled-event scalar equations, interpreted on the shared frame. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS LeanVM.Parameters
open RCSModel.XMSS.Production

theorem witnessWord_nativeRead {words} (column : Nat) (frame : Frame (64*words)) :
    evalWord (.witness column) frame.toField = readNative 0 (wordsOfFrame frame) column := by
  have projection := nativeWord (wordsOfFrame frame) column 1
  simpa only [evalWord,PortWord.linear,PortWord.affineConstant,add_zero,one_mul,
    frameOfWords_wordsOfFrame,readNative,Nat.mul_zero,Nat.not_lt_zero,ite_false,
    Nat.zero_add,Nat.sub_zero] using projection

def wordForm (column : Nat) : NativeForm := { terms := #[(column,(1,0))] }
def pairForm (lo hi : Nat) : NativeForm := { terms := #[(lo,(1,0)),(hi,(0,1))] }
def flagPlusOne (columns : Array Nat) : NativeForm := {flagForm columns with constant := (1,0)}

theorem wordForm_eval {words} (prefixWords column : Nat) (w : Fin words → UInt64) :
    nativeFormValue prefixWords w (wordForm column) = readNative prefixWords w column := by
  simp [nativeFormValue,wordForm,show coefficient (1,0) = 1 from rfl,
    show coefficient (0,0) = 0 from rfl]

theorem pairForm_eval {words} (prefixWords lo hi : Nat) (w : Fin words → UInt64) :
    nativeFormValue prefixWords w (pairForm lo hi) =
      readNative prefixWords w lo + y * readNative prefixWords w hi := by
  have second : coefficient (0,1) = y := by
    change E.ofLimbs 0 1 = y
    simp [ofLimbs_eq]
  simp [nativeFormValue,pairForm,second,show coefficient (1,0) = 1 from rfl,
    show coefficient (0,0) = 0 from rfl]

theorem flagPlusOne_eval {words} (prefixWords : Nat) (columns : Array Nat) (w : Fin words → UInt64) :
    nativeFormValue prefixWords w (flagPlusOne columns) =
      nativeFormValue prefixWords w (flagForm columns) + 1 := by
  simp [nativeFormValue,flagPlusOne,show coefficient (1,0) = 1 from rfl,
    show coefficient (0,0) = 0 from rfl, flagForm]

theorem readNative_base {words} (w : Fin words → UInt64) (column : Nat) :
    ∃ value : F64, readNative 0 w column = ofK value := by
  simp only [readNative,Nat.mul_zero,Nat.not_lt_zero,ite_false,Nat.zero_add,Nat.sub_zero]
  split
  · exact ⟨_,rfl⟩
  · exact ⟨0,ofK_zero.symm⟩

theorem pairRead_zero {words} (w : Fin words → UInt64) (lo hi : Nat)
    (zero : readNative 0 w lo + y*readNative 0 w hi = 0) :
    readNative 0 w lo = 0 ∧ readNative 0 w hi = 0 := by
  obtain ⟨a,ha⟩ := readNative_base w lo
  obtain ⟨b,hb⟩ := readNative_base w hi
  have encoded : E.ofLimbs a b = 0 := by
    rw [ofLimbs_eq]
    simpa only [ha,hb,mul_comm] using zero
  have first := congrArg (fun value : E => value.limb 0) encoded
  have second := congrArg (fun value : E => value.limb 1) encoded
  have az : a = 0 := by simpa only [limb_ofLimbs,Matrix.cons_val_zero,limb_zero] using first
  have bz : b = 0 := by simpa only [limb_ofLimbs,Matrix.cons_val_one,Matrix.cons_val_zero,limb_zero] using second
  simp [ha,hb,az,bz]

structure NativeRule (component : R1cs) (a b d : NativeForm) : Type where
  row : Fin component.native.size
  identity : component.native[row] = #[a,b,d]

def checkNativeRule (component : R1cs) (index : Nat) (a b d : NativeForm) :
    Except String (NativeRule component a b d) :=
  if identity : component.native[index]? = some #[a,b,d] then
    let bound : index < component.native.size := by
      obtain ⟨bound,_⟩ := Array.getElem_of_getElem? identity
      exact bound
    .ok ⟨⟨index,bound⟩,Option.some.inj ((Array.getElem?_eq_getElem bound).symm.trans identity)⟩
  else .error "native event data row changed"

theorem NativeRule.equation {component a b d} (rule : NativeRule component a b d)
    (frame : Frame (64*component.witnessWords))
    (holds : (component.toConcrete bus).field.Holds frame.toField) :
    nativeFormValue component.bitWords (wordsOfFrame frame) a *
      nativeFormValue component.bitWords (wordsOfFrame frame) b =
      nativeFormValue component.bitWords (wordsOfFrame frame) d :=
  native_row_equation component rule.row a b d rule.identity frame holds

structure ScalarMaskRule (component : R1cs) (columns : Array Nat)
    (lo hi tempLo tempHi outLo outHi : Nat) : Type where
  prefixZero : component.bitWords = 0
  product : NativeRule component (flagPlusOne columns) (pairForm lo hi) (pairForm tempLo tempHi)
  zero : NativeRule component {} {} (pairForm tempLo tempHi)
  low : NativeRule component (flagForm columns) (wordForm lo) (wordForm outLo)
  high : NativeRule component (flagForm columns) (wordForm hi) (wordForm outHi)

/-- If the activation is not one, the actual disabled-value and product rows
force both emitted scalar limbs to zero. No Boolean-flag premise is used. -/
theorem ScalarMaskRule.disabled {component columns lo hi tempLo tempHi outLo outHi}
    (rule : ScalarMaskRule component columns lo hi tempLo tempHi outLo outHi)
    (frame : Frame (64*component.witnessWords))
    (holds : (component.toConcrete bus).field.Holds frame.toField)
    (disabled : nativeFormValue 0 (wordsOfFrame frame) (flagForm columns) ≠ 1) :
    readNative 0 (wordsOfFrame frame) outLo = 0 ∧ readNative 0 (wordsOfFrame frame) outHi = 0 := by
  have product := rule.product.equation frame holds
  have zero := rule.zero.equation frame holds
  have low := rule.low.equation frame holds
  have high := rule.high.equation frame holds
  have empty : nativeFormValue 0 (wordsOfFrame frame) {} = 0 := by
    simp [nativeFormValue,show coefficient (0,0) = 0 from rfl]
  rw [rule.prefixZero,empty,zero_mul,pairForm_eval] at zero
  rw [rule.prefixZero,flagPlusOne_eval,pairForm_eval,pairForm_eval,← zero] at product
  have nonzero : nativeFormValue 0 (wordsOfFrame frame) (flagForm columns)+1 ≠ 0 :=
    fun h => disabled (CharTwo.add_eq_zero.mp h)
  have scalar := pairRead_zero (wordsOfFrame frame) lo hi ((mul_eq_zero.mp product).resolve_left nonzero)
  rw [rule.prefixZero,wordForm_eval,wordForm_eval,scalar.1,mul_zero] at low
  rw [rule.prefixZero,wordForm_eval,wordForm_eval,scalar.2,mul_zero] at high
  exact ⟨low.symm,high.symm⟩

inductive ObserveRule (component : R1cs) (columns : Array Nat) : PortWord → Type where
  | zero : ObserveRule component columns (.constant 0)
  | direct (column : Nat) (same : columns = #[column]) :
      ObserveRule component columns (.witness column)
  | linear (column : Nat) (row : NativeRule component {} {} (flagForm (columns ++ #[column]))) :
      ObserveRule component columns (.witness column)

def checkObserveRule (component : R1cs) (columns : Array Nat) (row : Nat) (word : PortWord) :
    Except String (ObserveRule component columns word) := match word with
  | .constant 0 => .ok .zero
  | .witness column =>
      if same : columns = #[column] then .ok (.direct column same)
      else do return .linear column (← checkNativeRule component row {} {} (flagForm (columns ++ #[column])))
  | _ => .error "masked event observation word changed"

theorem ObserveRule.equation {component columns word} (rule : ObserveRule component columns word)
    (prefixZero : component.bitWords = 0) (frame : Frame (64*component.witnessWords))
    (holds : (component.toConcrete bus).field.Holds frame.toField) :
    evalWord word frame.toField = 0 ∨
      evalWord word frame.toField = nativeFormValue 0 (wordsOfFrame frame) (flagForm columns) := by
  cases rule with
  | zero => left; simp [evalWord,PortWord.linear,PortWord.affineConstant,
      show word_to_F128 (0 : UInt64) = 0 from rfl]
  | direct column same =>
      right
      rw [same,witnessWord_nativeRead,flagForm_eval]
      simp
  | linear column row =>
      right
      have equation := row.equation frame holds
      have empty : nativeFormValue 0 (wordsOfFrame frame) {} = 0 := by
        simp [nativeFormValue,show coefficient (0,0) = 0 from rfl]
      rw [prefixZero,empty,zero_mul,flagForm_eval] at equation
      simp only [Array.toList_append,List.map_append,List.sum_append,
        List.map_singleton,List.sum_singleton] at equation
      rw [witnessWord_nativeRead,flagForm_eval]
      exact (CharTwo.add_eq_zero.mp equation.symm).symm

def zeroPort : PortWord := .constant 0

structure EventDataRule (component : R1cs) (slot : Fin component.sends.size)
    (columns : Array Nat) (tag : Nat) : Type where
  lo : Nat
  hi : Nat
  tempLo : Nat
  tempHi : Nat
  outLo : Nat
  outHi : Nat
  scalar : ScalarMaskRule component columns lo hi tempLo tempHi outLo outHi
  tagWord : component.sends[slot].getD 0 zeroPort = .witness tag
  observation : ObserveRule component columns (component.sends[slot].getD 4 zeroPort)
  reserved : component.sends[slot].getD 5 zeroPort = zeroPort
  scalarLow : component.sends[slot].getD 6 zeroPort = .witness outLo
  scalarHigh : component.sends[slot].getD 7 zeroPort = .witness outHi
  padded : component.sends[slot].getD 8 zeroPort = zeroPort

def requireWitness : PortWord → Except String Nat
  | .witness column => .ok column
  | _ => .error "masked scalar is not a physical word"

def checkEventDataRule (component : R1cs) (slot : Fin component.sends.size)
    (columns : Array Nat) (tag : Nat) (observeRow : Nat) :
    Except String (EventDataRule component slot columns tag) := do
  let value := ((component.native.getD (2+10*slot.val) #[]).getD 1 {}).terms
  let temp := ((component.native.getD (2+10*slot.val) #[]).getD 2 {}).terms
  let lo := (value.getD 0 (0,(0,0))).1
  let hi := (value.getD 1 (0,(0,0))).1
  let tempLo := (temp.getD 0 (0,(0,0))).1
  let tempHi := (temp.getD 1 (0,(0,0))).1
  let outLo ← requireWitness (component.sends[slot].getD 6 zeroPort)
  let outHi ← requireWitness (component.sends[slot].getD 7 zeroPort)
  let product ← checkNativeRule component (2+10*slot.val) (flagPlusOne columns)
    (pairForm lo hi) (pairForm tempLo tempHi)
  let zero ← checkNativeRule component (3+10*slot.val) {} {} (pairForm tempLo tempHi)
  let low ← checkNativeRule component (8+10*slot.val) (flagForm columns) (wordForm lo) (wordForm outLo)
  let high ← checkNativeRule component (9+10*slot.val) (flagForm columns) (wordForm hi) (wordForm outHi)
  let observation ← checkObserveRule component columns observeRow (component.sends[slot].getD 4 zeroPort)
  if prefixZero : component.bitWords = 0 then
    if shapes : component.sends[slot].getD 0 zeroPort = .witness tag ∧
        component.sends[slot].getD 5 zeroPort = zeroPort ∧
        component.sends[slot].getD 6 zeroPort = .witness outLo ∧
        component.sends[slot].getD 7 zeroPort = .witness outHi ∧
        component.sends[slot].getD 8 zeroPort = zeroPort then
      return ⟨lo,hi,tempLo,tempHi,outLo,outHi,⟨prefixZero,product,zero,low,high⟩,
        shapes.1,observation,shapes.2.1,shapes.2.2.1,shapes.2.2.2.1,shapes.2.2.2.2⟩
    else throw "masked event scalar/output layout changed"
  else throw "masked helper native prefix changed"

/-- A native event that collides with the ordinary call tag has only a
restricted first activation word; its other four potential flag words vanish.
This statement holds for every local frame, including disconnected cycles. -/
theorem EventDataRule.zero_tag {component slot columns tag}
    (rule : EventDataRule component slot columns tag) (tagRule : TagRule component columns tag)
    (frame : Frame (64*component.witnessWords))
    (holds : (component.toConcrete bus).field.Holds frame.toField)
    (zeroTag : evalWord (component.sends[slot].getD 0 zeroPort) frame.toField = 0) :
    (evalWord (component.sends[slot].getD 4 zeroPort) frame.toField = 0 ∨
      evalWord (component.sends[slot].getD 4 zeroPort) frame.toField = rogueFlag) ∧
      ∀ i : Fin 4, evalWord (component.sends[slot].getD (5+i.val) zeroPort) frame.toField = 0 := by
  have tagEquation := tagRule.equation frame holds
  rw [rule.tagWord,witnessWord_nativeRead] at zeroTag
  rw [rule.scalar.prefixZero,zeroTag] at tagEquation
  have on := mask_zero_flag tagEquation.symm
  have disabled := rule.scalar.disabled frame holds (on ▸ rogueFlag_ne_one)
  constructor
  · simpa only [on] using rule.observation.equation rule.scalar.prefixZero frame holds
  · intro i
    fin_cases i
    all_goals simp only [Nat.reduceAdd]
    · rw [rule.reserved]; simp [zeroPort,evalWord,PortWord.linear,PortWord.affineConstant,
        show word_to_F128 (0 : UInt64) = 0 from rfl]
    · rw [rule.scalarLow,witnessWord_nativeRead]; exact disabled.1
    · rw [rule.scalarHigh,witnessWord_nativeRead]; exact disabled.2
    · rw [rule.padded]; simp [zeroPort,evalWord,PortWord.linear,PortWord.affineConstant,
        show word_to_F128 (0 : UInt64) = 0 from rfl]

end RCSModel.Recursive.Components
