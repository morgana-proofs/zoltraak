module

public import RCSModel.Recursive.ComponentsCalls

/-! Classify every potential caller of the native transcript helpers.
The two masked-event sources remain explicit local proof obligations. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

inductive BoolWord : PortWord → Type where
  | constant (value : Nat) (binary : value.toUInt64 = 0 ∨ value.toUInt64 = 1) : BoolWord (.constant value)
  | affine (bits : Array BitForm) (binary : bits.size ≤ 1) : BoolWord (.affine bits)

def checkBoolWord (word : PortWord) : Except String (BoolWord word) := match word with
  | .constant value => if binary : value.toUInt64 = 0 ∨ value.toUInt64 = 1 then .ok (.constant value binary)
      else .error "constant word is not Boolean"
  | .affine bits => if binary : bits.size ≤ 1 then .ok (.affine bits binary)
      else .error "affine word has more than one bit"
  | .witness _ => .error "whole witness word needs a range proof"

theorem BoolWord.sound {source} (checked : BoolWord source) {wires} (frame : Frame wires)
    (actual : UInt64) (projection : evalWord source frame.toField = word_to_F128 actual) :
    actual = 0 ∨ actual = 1 := by
  cases checked with
  | constant value binary =>
    have encoded : word_to_F128 value.toUInt64 = word_to_F128 actual := by
      simpa [evalWord,PortWord.linear,PortWord.affineConstant] using projection
    exact (word_to_F128_injective encoded) ▸ binary
  | affine bits binary =>
    have word := word_to_F128_injective
      ((affine_port_word bits frame (by omega)).symm.trans projection)
    have bound := affineWord_bound bits frame (by omega)
    have small : (affineWord bits frame).toNat < 2 := lt_of_lt_of_le bound
      (show 2^bits.size ≤ 2^1 from Nat.pow_le_pow_right (by decide) binary)
    have choices : (affineWord bits frame).toNat = 0 ∨ (affineWord bits frame).toNat = 1 := by omega
    rcases choices with zero | one
    · left
      rw [← word]
      exact UInt64.toNat.inj zero
    · right
      rw [← word]
      exact UInt64.toNat.inj one

def BoolFlagWords (port : Array PortWord) (count : Nat) : Type :=
  ∀ i : Fin count, BoolWord (port.getD (4+i.val) (.constant 0))

def checkFlagWords (port : Array PortWord) (count : Nat) : Except String (BoolFlagWords port count) := do
  let checks := fun i : Fin count => checkBoolWord (port.getD (4+i.val) (.constant 0))
  if valid : ∀ i, (checks i).isOk then
    return fun i => (checks i).toOption.get (by
      have h := valid i
      cases lookup : checks i <;> simp_all [Except.isOk,Except.toBool,Except.toOption])
  else throw "caller flag words need native event equations"

inductive CallerCase (id : Nat) (port : Array PortWord) (callee : UInt64) (count : Nat) where
  | excluded : ExcludesCall port callee → CallerCase id port callee count
  | boolean : BoolFlagWords port count → CallerCase id port callee count
  | native (identity : id = 79 ∨ id = 81) : CallerCase id port callee count

def checkCaller (id : Nat) (port : Array PortWord) (callee : UInt64) (count : Nat) :
    Except String (CallerCase id port callee count) := do
  match excludeCall port callee with
  | .ok proof => return .excluded proof
  | .error _ =>
    match checkFlagWords port count with
    | .ok proof => return .boolean proof
    | .error _ =>
      if identity : id = 79 ∨ id = 81 then return .native identity
      else throw "unexpected potential caller of a native transcript helper"

def R1csCallerPolicy (component : R1cs) (id : Nat) (callee : UInt64) (count : Nat) : Type :=
  ∀ slot : Fin component.sends.size, CallerCase id component.sends[slot.val] callee count

def checkR1csCallers (component : R1cs) (id : Nat) (callee : UInt64) (count : Nat) :
    Except String (R1csCallerPolicy component id callee count) := do
  let checks := fun slot : Fin component.sends.size => checkCaller id component.sends[slot.val] callee count
  if valid : ∀ slot, (checks slot).isOk then
    return fun slot => (checks slot).toOption.get (by
      have h := valid slot
      cases lookup : checks slot <;> simp_all [Except.isOk,Except.toBool,Except.toOption])
  else throw "native-helper caller policy failed"

def ComponentCallerPolicy (component : Component) (id : Nat) (callee : UInt64) (count : Nat) : Type :=
  match component with
  | .r1cs data => R1csCallerPolicy data id callee count
  | .keccak => PUnit

def checkComponentCallers (component : Component) (id : Nat) (callee : UInt64) (count : Nat) :
    Except String (ComponentCallerPolicy component id callee count) := match component with
  | .r1cs data => checkR1csCallers data id callee count
  | .keccak => .ok .unit

def ProgramCallerPolicy (program : CheckedProgram) (callee : UInt64) (count : Nat) : Type :=
  ∀ id : Fin program.data.components.size,
    ComponentCallerPolicy program.data.components[id] id.val callee count

def checkProgramCallers (program : CheckedProgram) (callee : UInt64) (count : Nat) :
    Except String (ProgramCallerPolicy program callee count) := do
  let checks := fun id : Fin program.data.components.size =>
    checkComponentCallers program.data.components[id] id.val callee count
  if valid : ∀ id, (checks id).isOk then
    return fun id => (checks id).toOption.get (by
      have h := valid id
      cases lookup : checks id <;> simp_all [Except.isOk,Except.toBool,Except.toOption])
  else throw "program helper-caller classification failed"

structure CertifiedCallers (program : CheckedProgram) : Type where
  axis : ProgramCallerPolicy program 79 5
  coordinate : ProgramCallerPolicy program 81 1

def certifyCallers (program : CheckedProgram) : Except String (CertifiedCallers program) := do
  return ⟨← checkProgramCallers program 79 5, ← checkProgramCallers program 81 1⟩

end RCSModel.Recursive.Components
