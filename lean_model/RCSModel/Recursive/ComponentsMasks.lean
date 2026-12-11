module

public import RCSModel.Extraction.NativeRows
public import RCSModel.XMSS.LoopRows
public import LeanVM.Parameters.Field

/-! The actual native transcript tag equations. These do not assume Boolean
activation inputs; caller provenance is a separate global argument. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS LeanVM.Parameters
open RCSModel.XMSS.Production

def unusedTag : Nat := 7811896470567863122
def eventDelta : Nat := 799955182346567680
def unusedField : F128 := word_to_F128 unusedTag.toUInt64
def deltaField : F128 := word_to_F128 eventDelta.toUInt64
def rogueFlag : F128 := unusedField / deltaField

theorem deltaField_ne_zero : deltaField ≠ 0 := by
  intro zero
  have encoded : word_to_F128 eventDelta.toUInt64 = word_to_F128 0 := zero
  have words := word_to_F128_injective encoded
  exact (by decide : eventDelta.toUInt64 ≠ 0) words

theorem unusedField_ne_delta : unusedField ≠ deltaField := by
  intro equal
  have words := word_to_F128_injective equal
  exact (by decide : unusedTag.toUInt64 ≠ eventDelta.toUInt64) words

theorem rogueFlag_ne_one : rogueFlag ≠ 1 := by
  intro equal
  have relation := (div_eq_iff deltaField_ne_zero).mp equal
  exact unusedField_ne_delta (by simpa using relation)

theorem mask_zero_flag {on : F128} (zero : unusedField + deltaField*on = 0) : on = rogueFlag := by
  apply (eq_div_iff deltaField_ne_zero).mpr
  have shifted := congrArg (fun value => value + unusedField) zero
  have two : unusedField+unusedField = 0 := CharTwo.add_self_eq_zero _
  simpa only [show unusedField+deltaField*on+unusedField =
    (unusedField+unusedField)+on*deltaField by ac_rfl,two,zero_add] using shifted

theorem mask_rogue : unusedField + deltaField*rogueFlag = 0 := by
  have product : rogueFlag*deltaField = unusedField := (eq_div_iff deltaField_ne_zero).mp rfl
  rw [mul_comm deltaField rogueFlag,product]
  exact CharTwo.add_self_eq_zero _

theorem coefficient_base (value : Nat) : coefficient (value,0) = word_to_F128 value.toUInt64 := by
  change E.ofLimbs (word_to_F64 value.toUInt64) 0 = ofK (word_to_F64 value.toUInt64)
  exact (ofK_eq_ofLimbs _).symm

def flagForm (columns : Array Nat) : NativeForm :=
  { terms := columns.map fun column => (column,(1,0)) }

def tagForm (columns : Array Nat) (tag : Nat) : NativeForm :=
  { constant := (unusedTag,0), terms :=
      columns.map (fun column => (column,(eventDelta,0))) ++ #[(tag,(1,0))] }

theorem flagForm_eval {words} (columns : Array Nat) (prefixWords : Nat) (w : Fin words → UInt64) :
    nativeFormValue prefixWords w (flagForm columns) =
      (columns.toList.map fun column => readNative prefixWords w column).sum := by
  simp [nativeFormValue,flagForm,Function.comp_def,coefficient_base,
    show word_to_F128 (1 : UInt64) = 1 from rfl,
    show coefficient (0,0) = 0 from rfl]

theorem tagForm_eval {words} (columns : Array Nat) (tag prefixWords : Nat) (w : Fin words → UInt64) :
    nativeFormValue prefixWords w (tagForm columns tag) =
      deltaField * nativeFormValue prefixWords w (flagForm columns) + readNative prefixWords w tag + unusedField := by
  rw [flagForm_eval]
  have factor (xs : List Nat) : (xs.map fun i => deltaField * readNative prefixWords w i).sum =
      deltaField * (xs.map fun i => readNative prefixWords w i).sum := by
    induction xs with
    | nil => simp
    | cons i xs ih => simp [ih,mul_add]
  simp [nativeFormValue,tagForm,Function.comp_def,coefficient_base,deltaField,unusedField,
    show word_to_F128 (1 : UInt64) = 1 from rfl]
  exact factor columns.toList

theorem mask_equation {tag on : F128} (equation : 0 = deltaField*on+tag+unusedField) :
    tag = unusedField+deltaField*on := by
  have moved := congrArg (fun value => value + (unusedField+deltaField*on)) equation
  have two (x : F128) : x+x = 0 := CharTwo.add_self_eq_zero x
  simpa only [zero_add,show deltaField*on+tag+unusedField+(unusedField+deltaField*on) =
    tag+(unusedField+unusedField)+(deltaField*on+deltaField*on) by ac_rfl,two,add_zero] using moved.symm

structure TagRule (component : R1cs) (columns : Array Nat) (tag : Nat) : Type where
  row : Fin component.native.size
  identity : component.native[row] = #[{}, {}, tagForm columns tag]

def checkTagRule (component : R1cs) (index : Nat) (columns : Array Nat) (tag : Nat) :
    Except String (TagRule component columns tag) :=
  if identity : component.native[index]? = some #[{}, {}, tagForm columns tag] then
    let bound : index < component.native.size := by
      obtain ⟨bound,_⟩ := Array.getElem_of_getElem? identity
      exact bound
    let shape := Option.some.inj ((Array.getElem?_eq_getElem bound).symm.trans identity)
    .ok ⟨⟨index,bound⟩,shape⟩
  else .error "native masked-event tag row changed"

theorem TagRule.equation {component columns tag} (rule : TagRule component columns tag)
    (frame : Frame (64*component.witnessWords))
    (holds : (component.toConcrete bus).field.Holds frame.toField) :
    readNative component.bitWords (wordsOfFrame frame) tag =
      unusedField + deltaField * nativeFormValue component.bitWords (wordsOfFrame frame) (flagForm columns) := by
  have row := native_row_equation component rule.row _ _ _ rule.identity frame holds
  have zero : nativeFormValue component.bitWords (wordsOfFrame frame) {} = 0 := by
    simp [nativeFormValue,show coefficient (0,0) = 0 from rfl]
  rw [zero,zero_mul,tagForm_eval] at row
  exact mask_equation row

def axisColumns (slot : Fin 13) : Array Nat :=
  if slot.val < 6 then #[2] else if slot.val < 9 then #[3]
  else if slot.val < 11 then #[4,5] else if slot.val = 11 then #[5] else #[6]

def axisTag (slot : Fin 13) : Nat :=
  #[19,31,43,55,67,79,91,103,115,127,140,153,165].getD slot.val 0

structure CertifiedMaskTags (program : CheckedProgram) : Type where
  axis : SourceComponent program 79
  coordinate : SourceComponent program 81
  axisTags : ∀ slot : Fin 13, TagRule axis.component (axisColumns slot) (axisTag slot)
  coordinateTags : ∀ slot : Fin 3, TagRule coordinate.component #[2] (11+12*slot.val)

def certifyMaskTags (program : CheckedProgram) : Except String (CertifiedMaskTags program) := do
  let axis ← sourceComponent program 79
  let coordinate ← sourceComponent program 81
  let a := fun slot : Fin 13 => checkTagRule axis.component (4+10*slot.val) (axisColumns slot) (axisTag slot)
  let c := fun slot : Fin 3 => checkTagRule coordinate.component (4+10*slot.val) #[2] (11+12*slot.val)
  if av : ∀ slot, (a slot).isOk then
    if cv : ∀ slot, (c slot).isOk then
      let aa := fun slot => (a slot).toOption.get (by
        have h := av slot
        cases lookup : a slot <;> simp_all [Except.isOk,Except.toBool,Except.toOption])
      let cc := fun slot => (c slot).toOption.get (by
        have h := cv slot
        cases lookup : c slot <;> simp_all [Except.isOk,Except.toBool,Except.toOption])
      return ⟨axis,coordinate,aa,cc⟩
    else throw "coordinate transcript tag rows changed"
  else throw "axis transcript tag rows changed"

end RCSModel.Recursive.Components
