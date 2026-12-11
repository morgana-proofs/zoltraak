module

public import RCSModel.Recursive.ComponentsNativeTags
public import RCSModel.Recursive.ComponentsReceivers

/-! Checked sender locations for a tagged protocol bus, including the native
masked-event exceptions discharged by the global activation invariant. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

inductive SenderCase (id slot : Nat) (port : Array PortWord) (tag : UInt64) (allowed : AllowedReceivers) where
  | member : (id,slot) ∈ allowed → SenderCase id slot port tag allowed
  | excluded : ExcludesWord (port.getD 0 zeroPort) tag → SenderCase id slot port tag allowed
  | native : (id = 79 ∨ id = 81) → SenderCase id slot port tag allowed

def checkSender (id slot : Nat) (port : Array PortWord) (tag : UInt64) (allowed : AllowedReceivers) :
    Except String (SenderCase id slot port tag allowed) := do
  if member : (id,slot) ∈ allowed then return .member member
  else
    match excludeWord (port.getD 0 zeroPort) tag with
    | .ok excluded => return .excluded excluded
    | .error _ =>
      if native : id = 79 ∨ id = 81 then return .native native
      else throw "unexpected tagged-bus sender"

def R1csSenderPolicy (component : R1cs) (id : Nat) (tag : UInt64) (allowed : AllowedReceivers) : Type :=
  ∀ slot : Fin component.sends.size, SenderCase id slot.val component.sends[slot] tag allowed

def checkR1csSenders (component : R1cs) (id : Nat) (tag : UInt64) (allowed : AllowedReceivers) :
    Except String (R1csSenderPolicy component id tag allowed) := do
  let checks := fun slot : Fin component.sends.size => checkSender id slot.val component.sends[slot] tag allowed
  if valid : ∀ slot, (checks slot).isOk then
    return fun slot => (checks slot).toOption.get (by
      have h := valid slot
      cases lookup : checks slot <;> simp_all [Except.isOk,Except.toBool,Except.toOption])
  else throw "component tagged-bus sender policy failed"

def ComponentSenderPolicy (component : Component) (id : Nat) (tag : UInt64) (allowed : AllowedReceivers) : Type :=
  match component with
  | .r1cs data => R1csSenderPolicy data id tag allowed
  | .keccak => PUnit

def checkComponentSenders (component : Component) (id : Nat) (tag : UInt64) (allowed : AllowedReceivers) :
    Except String (ComponentSenderPolicy component id tag allowed) := match component with
  | .r1cs data => checkR1csSenders data id tag allowed
  | .keccak => .ok .unit

def ProgramSenderPolicy (program : CheckedProgram) (tag : UInt64) (allowed : AllowedReceivers) : Type :=
  ∀ id : Fin program.data.components.size, ComponentSenderPolicy program.data.components[id] id.val tag allowed

def checkProgramSenders (program : CheckedProgram) (tag : UInt64) (allowed : AllowedReceivers) :
    Except String (ProgramSenderPolicy program tag allowed) := do
  let checks := fun id : Fin program.data.components.size => checkComponentSenders program.data.components[id] id.val tag allowed
  if valid : ∀ id, (checks id).isOk then
    return fun id => (checks id).toOption.get (by
      have h := valid id
      cases lookup : checks id <;> simp_all [Except.isOk,Except.toBool,Except.toOption])
  else throw "program tagged-bus sender policy failed"

theorem ProgramSenderPolicy.classify {program : CheckedProgram} {tag allowed}
    (policy : ProgramSenderPolicy program tag allowed) (width : 1 ≤ program.data.config.bus_words)
    (id : Fin program.toConcrete.n_components)
    (ports : AbstractPermCS.Ports (Message program.data.config.bus_words)
      (program.toConcrete.toAbstract id).n_send (program.toConcrete.toAbstract id).n_receive)
    (valid : (program.toConcrete.toAbstract id).relation ports)
    (slot : Fin (program.toConcrete.toAbstract id).n_send)
    (tagged : ports.send slot ⟨0,by omega⟩ = tag) :
    (id.val,slot.val) ∈ allowed ∨ id.val = 79 ∨ id.val = 81 := by
  have bound : id.val < program.data.components.size := id.isLt
  have certificate : ComponentSenderPolicy program.data.components[id.val] id.val tag allowed := policy id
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
    have typed : R1csSenderPolicy component id.val tag allowed := by
      simpa only [ComponentSenderPolicy,raw] using certificate
    let adjusted := Fin.cast (congrArg AbstractPermCS.Component.n_send identity) slot
    have preserved : transferred.send adjusted = ports.send slot :=
      AbstractPermCS.Component.castPorts_send identity ports slot
    cases typed adjusted with
    | member member => exact .inl member
    | excluded excluded =>
      obtain ⟨frame,_,_,sent,_⟩ := localValid
      have projection : evalWord (component.sends[adjusted].getD 0 zeroPort) frame.toField =
          word_to_F128 (transferred.send adjusted ⟨0,by omega⟩) := congrFun sent (adjusted,⟨0,by omega⟩)
      exact False.elim ((excluded.sound frame _ projection) ((congrFun preserved _).trans tagged))
    | native native => exact .inr native
  | keccak =>
    have source : program.data.components[id.val]? = some .keccak :=
      (Array.getElem?_eq_getElem bound).trans (congrArg some raw)
    obtain ⟨fits,component⟩ := program.component_eq_keccak id source
    have countZero : (program.toConcrete.toAbstract id).n_send = 0 := by
      unfold Program.toAbstract
      rw [component]
      rfl
    exact Fin.elim0 (Fin.cast countZero slot)

theorem ProgramSenderPolicy.allowed {program : CheckedProgram} {tag allowed}
    (policy : ProgramSenderPolicy program tag allowed) (inputs : CertifiedMaskInputs program)
    (callers : CertifiedCallers program) (different : MaskExcludedTag tag)
    (width : 9 ≤ program.data.config.bus_words)
    {statement : AbstractPermCS.Statement (Message program.data.config.bus_words)}
    (noAxis : NoPublicCall (by omega) statement 79) (noCoordinate : NoPublicCall (by omega) statement 81)
    (trace : AbstractPermCS.Trace program.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies program.toConcrete.toAbstract statement trace)
    (id : Fin program.toConcrete.n_components) (visit : Fin (trace.n_cmp_inst id))
    (slot : Fin (program.toConcrete.toAbstract id).n_send)
    (tagged : (trace.ports id visit).send slot ⟨0,by omega⟩ = tag) : (id.val,slot.val) ∈ allowed := by
  rcases policy.classify (by omega) id (trace.ports id visit) (valid.1 id visit) slot tagged with member | native
  · exact member
  · exact False.elim ((inputs.native_excludes_tag callers width noAxis noCoordinate trace valid id native visit slot tag different) tagged)

end RCSModel.Recursive.Components
