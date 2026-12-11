module

public import RCSModel.Recursive.ComponentsTags
public import RCSModel.Recursive.Components
public import RCSModel.AbstractPermCS.Transport

/-! Checked confinement of tagged receipts across the complete program,
including affine tag words in unrelated recursive verifier components. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

abbrev AllowedReceivers := List (Nat × Nat)

def R1csReceiverPolicy (component : R1cs) (id : Nat) (target : UInt64)
    (allowed : AllowedReceivers) : Type :=
  ∀ slot : Fin component.receives.size,
    PLift ((id,slot.val) ∈ allowed) ⊕
      ExcludesWord ((component.receives[slot.val]).getD 0 (.constant 0)) target

def checkR1csReceivers (component : R1cs) (id : Nat) (target : UInt64)
    (allowed : AllowedReceivers) : Except String (R1csReceiverPolicy component id target allowed) := do
  let checks : ∀ slot : Fin component.receives.size, Except String
      (PLift ((id,slot.val) ∈ allowed) ⊕
        ExcludesWord ((component.receives[slot.val]).getD 0 (.constant 0)) target) := fun slot => do
    if permitted : (id,slot.val) ∈ allowed then return .inl ⟨permitted⟩
    else return .inr (← excludeWord ((component.receives[slot.val]).getD 0 (.constant 0)) target)
  if valid : ∀ slot, (checks slot).isOk then
    return fun slot => (checks slot).toOption.get (by
      have h := valid slot
      cases lookup : checks slot <;> simp_all [Except.isOk, Except.toBool, Except.toOption])
  else throw "program has an unclassified receipt for the selected tag"

def ComponentReceiverPolicy (component : Component) (id : Nat) (target : UInt64)
    (allowed : AllowedReceivers) : Type :=
  match component with
  | .r1cs data => R1csReceiverPolicy data id target allowed
  | .keccak => PLift ((0 : UInt64) ≠ target)

def checkComponentReceivers (component : Component) (id : Nat) (target : UInt64)
    (allowed : AllowedReceivers) : Except String (ComponentReceiverPolicy component id target allowed) :=
  match component with
  | .r1cs data => checkR1csReceivers data id target allowed
  | .keccak =>
    if different : (0 : UInt64) ≠ target then .ok ⟨different⟩
    else .error "Keccak also receives ordinary call receipts"

def ProgramReceiverPolicy (program : CheckedProgram) (target : UInt64)
    (allowed : AllowedReceivers) : Type :=
  ∀ id : Fin program.data.components.size,
    ComponentReceiverPolicy program.data.components[id] id.val target allowed

def checkProgramReceivers (program : CheckedProgram) (target : UInt64)
    (allowed : AllowedReceivers) : Except String (ProgramReceiverPolicy program target allowed) := do
  let checks := fun id : Fin program.data.components.size =>
    checkComponentReceivers program.data.components[id] id.val target allowed
  if valid : ∀ id, (checks id).isOk then
    return fun id => (checks id).toOption.get (by
      have h := valid id
      cases lookup : checks id <;> simp_all [Except.isOk, Except.toBool, Except.toOption])
  else throw "program receiver confinement check failed"

theorem R1csReceiverPolicy.allowed {component id target allowed}
    (policy : R1csReceiverPolicy component id target allowed) (width : 0 < bus)
    (ports : AbstractPermCS.Ports (Message bus) component.sends.size component.receives.size)
    (valid : (component.toConcrete bus).toAbstract.relation ports)
    (slot : Fin component.receives.size) (tag : ports.receive slot ⟨0,width⟩ = target) :
    (id,slot.val) ∈ allowed := by
  cases policy slot with
  | inl member => exact member.down
  | inr excluded => exact False.elim ((received_excludes component ports valid slot ⟨0,width⟩ target excluded) tag)

theorem keccak_receive_tag {bus} (id : UInt64) (fits : 52 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 0 1)
    (valid : (keccakComponent id fits).relation ports) (slot : Fin 1) :
    ports.receive slot ⟨0,by omega⟩ = 0 := by
  obtain ⟨input,output,_,receipt⟩ := valid
  have zero : slot = 0 := Fin.eq_zero slot
  rw [zero,receipt]
  simp [Fin.rightpad, Fin.cons]

/-- Receipt confinement applies directly to the actual extracted program's
relation, with its dependent slot counts transported without changing words. -/
theorem ProgramReceiverPolicy.allowed {program : CheckedProgram} {target allowed}
    (policy : ProgramReceiverPolicy program target allowed) (width : 0 < program.data.config.bus_words)
    (id : Fin program.toConcrete.n_components)
    (ports : AbstractPermCS.Ports (Message program.data.config.bus_words)
      (program.toConcrete.toAbstract id).n_send (program.toConcrete.toAbstract id).n_receive)
    (valid : (program.toConcrete.toAbstract id).relation ports)
    (slot : Fin (program.toConcrete.toAbstract id).n_receive)
    (tag : ports.receive slot ⟨0,width⟩ = target) : (id.val,slot.val) ∈ allowed := by
  have bound : id.val < program.data.components.size := id.isLt
  have certificate : ComponentReceiverPolicy program.data.components[id.val] id.val target allowed := policy id
  cases raw : program.data.components[id.val] with
  | r1cs component =>
    have source : program.data.components[id.val]? = some (.r1cs component) := by
      exact (Array.getElem?_eq_getElem bound).trans (congrArg some raw)
    have identity : program.toConcrete.toAbstract id =
        (component.toConcrete program.data.config.bus_words).toAbstract := by
      unfold Program.toAbstract
      rw [program.component_eq id component source]
    let transferred := AbstractPermCS.Component.castPorts identity ports
    have localValid := AbstractPermCS.Component.castPorts_relation identity ports valid
    have typed : R1csReceiverPolicy component id.val target allowed := by
      simpa only [ComponentReceiverPolicy,raw] using certificate
    have count : (program.toConcrete.toAbstract id).n_receive = component.receives.size :=
      congrArg AbstractPermCS.Component.n_receive identity
    let adjusted := Fin.cast count slot
    have preserved : transferred.receive adjusted = ports.receive slot :=
      AbstractPermCS.Component.castPorts_receive identity ports slot
    exact typed.allowed width transferred localValid adjusted ((congrFun preserved ⟨0,width⟩).trans tag)
  | keccak =>
    have source : program.data.components[id.val]? = some .keccak := by
      exact (Array.getElem?_eq_getElem bound).trans (congrArg some raw)
    obtain ⟨fits, component⟩ := program.component_eq_keccak id source
    have identity : program.toConcrete.toAbstract id =
        keccakComponent (UInt64.ofNatLT id.val (lt_of_lt_of_le id.isLt program.toConcrete.ids_fit)) fits := by
      unfold Program.toAbstract
      rw [component]
    let transferred := AbstractPermCS.Component.castPorts identity ports
    have localValid := AbstractPermCS.Component.castPorts_relation identity ports valid
    have zero := keccak_receive_tag _ fits transferred localValid
      (Fin.cast (congrArg AbstractPermCS.Component.n_receive identity) slot)
    have preserved := congrFun (AbstractPermCS.Component.castPorts_receive identity ports slot) ⟨0,width⟩
    have different : (0 : UInt64) ≠ target := by
      exact (show PLift ((0 : UInt64) ≠ target) from by
        simpa only [ComponentReceiverPolicy,raw] using certificate).down
    exact False.elim (different (zero.symm.trans (preserved.trans tag)))

structure CertifiedReceivers (program : CheckedProgram) : Type where
  cursors : ProgramReceiverPolicy program cursorTag.toUInt64 [(1,0),(2,0),(20,0)]
  output : ProgramReceiverPolicy program outputTag.toUInt64 [(21,0),(22,0)]
  children : ProgramReceiverPolicy program childInputTag.toUInt64 [(30,0)]
  rom : ProgramReceiverPolicy program 2 [(3,1),(31,1)]

def certifyReceivers (program : CheckedProgram) : Except String (CertifiedReceivers program) := do
  return ⟨← checkProgramReceivers program cursorTag.toUInt64 [(1,0),(2,0),(20,0)],
    ← checkProgramReceivers program outputTag.toUInt64 [(21,0),(22,0)],
    ← checkProgramReceivers program childInputTag.toUInt64 [(30,0)],
    ← checkProgramReceivers program 2 [(3,1),(31,1)]⟩

end RCSModel.Recursive.Components
