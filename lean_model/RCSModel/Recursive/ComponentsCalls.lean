module

public import RCSModel.Recursive.ComponentsReceivers

/-! Pairwise tag/callee confinement for the public entry and ordinary calls. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

inductive ExcludesCall (port : Array PortWord) (callee : UInt64) where
  | tag : ExcludesWord (port.getD 0 (.constant 0)) 0 → ExcludesCall port callee
  | key : ExcludesWord (port.getD 1 (.constant 0)) callee → ExcludesCall port callee

def excludeCall (port : Array PortWord) (callee : UInt64) : Except String (ExcludesCall port callee) := do
  match excludeWord (port.getD 0 (.constant 0)) 0 with
  | .ok proof => return .tag proof
  | .error _ => return .key (← excludeWord (port.getD 1 (.constant 0)) callee)

def R1csCallPolicy (component : R1cs) (id : Nat) (callee : UInt64)
    (allowed : AllowedReceivers) : Type := ∀ slot : Fin component.receives.size,
      PLift ((id,slot.val) ∈ allowed) ⊕ ExcludesCall component.receives[slot.val] callee

def checkR1csCalls (component : R1cs) (id : Nat) (callee : UInt64)
    (allowed : AllowedReceivers) : Except String (R1csCallPolicy component id callee allowed) := do
  let checks : ∀ slot : Fin component.receives.size, Except String
      (PLift ((id,slot.val) ∈ allowed) ⊕ ExcludesCall component.receives[slot.val] callee) := fun slot => do
    if member : (id,slot.val) ∈ allowed then return .inl ⟨member⟩
    else return .inr (← excludeCall component.receives[slot.val] callee)
  if valid : ∀ slot, (checks slot).isOk then
    return fun slot => (checks slot).toOption.get (by
      have h := valid slot
      cases lookup : checks slot <;> simp_all [Except.isOk, Except.toBool, Except.toOption])
  else throw "ordinary call receiver confinement failed"

def ComponentCallPolicy (component : Component) (id : Nat) (callee : UInt64)
    (allowed : AllowedReceivers) : Type := match component with
  | .r1cs data => R1csCallPolicy data id callee allowed
  | .keccak => PLift (id.toUInt64 ≠ callee ∨ (id,0) ∈ allowed)

def checkComponentCalls (component : Component) (id : Nat) (callee : UInt64)
    (allowed : AllowedReceivers) : Except String (ComponentCallPolicy component id callee allowed) :=
  match component with
  | .r1cs data => checkR1csCalls data id callee allowed
  | .keccak => if ok : id.toUInt64 ≠ callee ∨ (id,0) ∈ allowed then .ok ⟨ok⟩
      else .error "exceptional Keccak receipt outside permitted slots"

def ProgramCallPolicy (program : CheckedProgram) (callee : UInt64)
    (allowed : AllowedReceivers) : Type := ∀ id : Fin program.data.components.size,
      ComponentCallPolicy program.data.components[id] id.val callee allowed

def checkProgramCalls (program : CheckedProgram) (callee : UInt64)
    (allowed : AllowedReceivers) : Except String (ProgramCallPolicy program callee allowed) := do
  let checks := fun id : Fin program.data.components.size =>
    checkComponentCalls program.data.components[id] id.val callee allowed
  if valid : ∀ id, (checks id).isOk then
    return fun id => (checks id).toOption.get (by
      have h := valid id
      cases lookup : checks id <;> simp_all [Except.isOk, Except.toBool, Except.toOption])
  else throw "program call receiver confinement failed"

theorem R1csCallPolicy.allowed {component id callee allowed}
    (policy : R1csCallPolicy component id callee allowed) (width : 2 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) component.sends.size component.receives.size)
    (valid : (component.toConcrete bus).toAbstract.relation ports)
    (slot : Fin component.receives.size)
    (tag : ports.receive slot ⟨0,by omega⟩ = 0)
    (key : ports.receive slot ⟨1,by omega⟩ = callee) : (id,slot.val) ∈ allowed := by
  cases policy slot with
  | inl member => exact member.down
  | inr excluded =>
    cases excluded with
    | tag excluded => exact False.elim ((received_excludes component ports valid slot ⟨0,by omega⟩ 0 excluded) tag)
    | key excluded => exact False.elim ((received_excludes component ports valid slot ⟨1,by omega⟩ callee excluded) key)

theorem keccak_receive_key {bus} (id : UInt64) (fits : 52 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 0 1)
    (valid : (keccakComponent id fits).relation ports) (slot : Fin 1) :
    ports.receive slot ⟨1,by omega⟩ = id := by
  obtain ⟨input,output,_,receipt⟩ := valid
  have zero : slot = 0 := Fin.eq_zero slot
  rw [zero,receipt]
  simp only [Fin.rightpad, Fin.cons, Fin.cases]
  change Fin.induction 0 (fun i (_ : UInt64) =>
    Fin.induction id (fun j (_ : UInt64) => Fin.append input output j) i)
    (Fin.succ (0 : Fin 51)) = id
  simp only [Fin.induction_succ, Fin.induction_zero]

theorem ProgramCallPolicy.allowed {program : CheckedProgram} {callee allowed}
    (policy : ProgramCallPolicy program callee allowed) (width : 2 ≤ program.data.config.bus_words)
    (id : Fin program.toConcrete.n_components)
    (ports : AbstractPermCS.Ports (Message program.data.config.bus_words)
      (program.toConcrete.toAbstract id).n_send (program.toConcrete.toAbstract id).n_receive)
    (valid : (program.toConcrete.toAbstract id).relation ports)
    (slot : Fin (program.toConcrete.toAbstract id).n_receive)
    (tag : ports.receive slot ⟨0,by omega⟩ = 0)
    (key : ports.receive slot ⟨1,by omega⟩ = callee) : (id.val,slot.val) ∈ allowed := by
  have bound : id.val < program.data.components.size := id.isLt
  have certificate : ComponentCallPolicy program.data.components[id.val] id.val callee allowed := policy id
  cases raw : program.data.components[id.val] with
  | r1cs component =>
    have source : program.data.components[id.val]? = some (.r1cs component) :=
      (Array.getElem?_eq_getElem bound).trans (congrArg some raw)
    have identity : program.toConcrete.toAbstract id =
        (component.toConcrete program.data.config.bus_words).toAbstract := by
      unfold Program.toAbstract
      rw [program.component_eq id component source]
    let transferred := AbstractPermCS.Component.castPorts identity ports
    have localValid := AbstractPermCS.Component.castPorts_relation identity ports valid
    have typed : R1csCallPolicy component id.val callee allowed := by
      simpa only [ComponentCallPolicy,raw] using certificate
    have count : (program.toConcrete.toAbstract id).n_receive = component.receives.size :=
      congrArg AbstractPermCS.Component.n_receive identity
    let adjusted := Fin.cast count slot
    have preserved : transferred.receive adjusted = ports.receive slot :=
      AbstractPermCS.Component.castPorts_receive identity ports slot
    exact typed.allowed width transferred localValid adjusted
      ((congrFun preserved ⟨0,by omega⟩).trans tag) ((congrFun preserved ⟨1,by omega⟩).trans key)
  | keccak =>
    have source : program.data.components[id.val]? = some .keccak :=
      (Array.getElem?_eq_getElem bound).trans (congrArg some raw)
    obtain ⟨fits, component⟩ := program.component_eq_keccak id source
    have identity : program.toConcrete.toAbstract id =
        keccakComponent (UInt64.ofNatLT id.val (lt_of_lt_of_le id.isLt program.toConcrete.ids_fit)) fits := by
      unfold Program.toAbstract
      rw [component]
    let transferred := AbstractPermCS.Component.castPorts identity ports
    have localValid := AbstractPermCS.Component.castPorts_relation identity ports valid
    have actual := keccak_receive_key _ fits transferred localValid
      (Fin.cast (congrArg AbstractPermCS.Component.n_receive identity) slot)
    have preserved := congrFun (AbstractPermCS.Component.castPorts_receive identity ports slot) ⟨1,by omega⟩
    have rule : id.val.toUInt64 ≠ callee ∨ (id.val,0) ∈ allowed :=
      (show PLift _ from by simpa only [ComponentCallPolicy,raw] using certificate).down
    have named : id.val.toUInt64 = callee := by
      simpa only [UInt64.ofNatLT_eq_ofNat] using actual.symm.trans (preserved.trans key)
    have first := Fin.eq_zero (Fin.cast (congrArg AbstractPermCS.Component.n_receive identity) slot : Fin 1)
    have zero : slot.val = 0 := congrArg Fin.val first
    rw [zero]
    exact rule.resolve_left (not_not_intro named)

structure CertifiedCalls (program : CheckedProgram) : Type where
  root : ProgramCallPolicy program 0 [(0,0)]
  xmss : ProgramCallPolicy program 3 [(3,0)]

def certifyCalls (program : CheckedProgram) : Except String (CertifiedCalls program) := do
  return ⟨← checkProgramCalls program 0 [(0,0)], ← checkProgramCalls program 3 [(3,0)]⟩

end RCSModel.Recursive.Components
