module

public import RCSModel.Recursive.ComponentsNativeROM
public import RCSModel.XMSS.TaggedTrace

/-! Signer-ROM authenticity for the actual aggregate trace. Static tag checks
cover ordinary sends; the native exceptions use the cycle-safe flag invariant. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

def R1csRomPolicy (component : R1cs) (id : Nat) : Type :=
  ∀ slot : Fin component.sends.size,
    ExcludesWord (component.sends[slot].getD 0 zeroPort) 2 ⊕ PLift (id = 79 ∨ id = 81)

def checkRomSend (id : Nat) (port : Array PortWord) :
    Except String (ExcludesWord (port.getD 0 zeroPort) 2 ⊕ PLift (id = 79 ∨ id = 81)) :=
  match excludeWord (port.getD 0 zeroPort) 2 with
  | .ok excluded => .ok (.inl excluded)
  | .error _ =>
    if native : id = 79 ∨ id = 81 then .ok (.inr (PLift.up native))
    else .error "unexpected component can send a signer-ROM tag"

def checkR1csRomPolicy (component : R1cs) (id : Nat) : Except String (R1csRomPolicy component id) := do
  let checks := fun slot : Fin component.sends.size => checkRomSend id component.sends[slot]
  if valid : ∀ slot, (checks slot).isOk then
    return fun slot => (checks slot).toOption.get (by
      have h := valid slot
      cases lookup : checks slot <;> simp_all [Except.isOk,Except.toBool,Except.toOption])
  else throw "signer-ROM sender classification failed"

def ComponentRomPolicy (component : Component) (id : Nat) : Type :=
  match component with
  | .r1cs data => R1csRomPolicy data id
  | .keccak => PUnit

def checkComponentRomPolicy (component : Component) (id : Nat) : Except String (ComponentRomPolicy component id) :=
  match component with
  | .r1cs data => checkR1csRomPolicy data id
  | .keccak => .ok .unit

def ProgramRomPolicy (program : CheckedProgram) : Type :=
  ∀ id : Fin program.data.components.size, ComponentRomPolicy program.data.components[id] id.val

def checkProgramRomPolicy (program : CheckedProgram) : Except String (ProgramRomPolicy program) := do
  let checks := fun id : Fin program.data.components.size => checkComponentRomPolicy program.data.components[id] id.val
  if valid : ∀ id, (checks id).isOk then
    return fun id => (checks id).toOption.get (by
      have h := valid id
      cases lookup : checks id <;> simp_all [Except.isOk,Except.toBool,Except.toOption])
  else throw "whole-program signer-ROM sender classification failed"

theorem ProgramRomPolicy.classify {program : CheckedProgram} (policy : ProgramRomPolicy program)
    (width : 1 ≤ program.data.config.bus_words) (id : Fin program.toConcrete.n_components)
    (ports : AbstractPermCS.Ports (Message program.data.config.bus_words)
      (program.toConcrete.toAbstract id).n_send (program.toConcrete.toAbstract id).n_receive)
    (valid : (program.toConcrete.toAbstract id).relation ports)
    (slot : Fin (program.toConcrete.toAbstract id).n_send) :
    ports.send slot ⟨0,by omega⟩ ≠ 2 ∨ id.val = 79 ∨ id.val = 81 := by
  have bound : id.val < program.data.components.size := id.isLt
  have certificate : ComponentRomPolicy program.data.components[id.val] id.val := policy id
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
    have typed : R1csRomPolicy component id.val := by
      simpa only [ComponentRomPolicy,raw] using certificate
    let adjusted := Fin.cast (congrArg AbstractPermCS.Component.n_send identity) slot
    have preserved : transferred.send adjusted = ports.send slot :=
      AbstractPermCS.Component.castPorts_send identity ports slot
    cases typed adjusted with
    | inl excluded =>
      left
      obtain ⟨frame,_,_,sent,_⟩ := localValid
      have projection : evalWord (component.sends[adjusted].getD 0 zeroPort) frame.toField =
          word_to_F128 (transferred.send adjusted ⟨0,by omega⟩) := congrFun sent (adjusted,⟨0,by omega⟩)
      rw [preserved] at projection
      exact excluded.sound frame _ projection
    | inr native => exact .inr native.down
  | keccak =>
    have source : program.data.components[id.val]? = some .keccak :=
      (Array.getElem?_eq_getElem bound).trans (congrArg some raw)
    obtain ⟨fits,component⟩ := program.component_eq_keccak id source
    have countZero : (program.toConcrete.toAbstract id).n_send = 0 := by
      unfold Program.toAbstract
      rw [component]
      rfl
    exact Fin.elim0 (Fin.cast countZero slot)

theorem no_internal_rom {program : CheckedProgram} (policy : ProgramRomPolicy program)
    (inputs : CertifiedMaskInputs program) (callers : CertifiedCallers program)
    (width : 9 ≤ program.data.config.bus_words)
    {statement : AbstractPermCS.Statement (Message program.data.config.bus_words)}
    (noAxis : NoPublicCall (by omega) statement 79) (noCoordinate : NoPublicCall (by omega) statement 81)
    (trace : AbstractPermCS.Trace program.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies program.toConcrete.toAbstract statement trace)
    (id : Fin program.toConcrete.n_components) (visit : Fin (trace.n_cmp_inst id))
    (output : Fin (program.toConcrete.toAbstract id).n_send) :
    (trace.ports id visit).send output ⟨0,by omega⟩ ≠ 2 := by
  rcases policy.classify (by omega) id (trace.ports id visit) (valid.1 id visit) output with safe | axis | coordinate
  · exact safe
  · exact inputs.axis_no_rom callers width noAxis trace valid id axis visit output
  · exact inputs.coordinate_no_rom callers width noCoordinate trace valid id coordinate visit output

/-- Every actual ROM receipt is one of the public signer messages. The result
uses multiset balance and rules out all internal sources, including cycles. -/
theorem rom_receive_public {program : CheckedProgram} (policy : ProgramRomPolicy program)
    (inputs : CertifiedMaskInputs program) (callers : CertifiedCallers program)
    (width : 9 ≤ program.data.config.bus_words)
    {statement : AbstractPermCS.Statement (Message program.data.config.bus_words)}
    (noAxis : NoPublicCall (by omega) statement 79) (noCoordinate : NoPublicCall (by omega) statement 81)
    (trace : AbstractPermCS.Trace program.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies program.toConcrete.toAbstract statement trace)
    (id : Fin program.toConcrete.n_components) (visit : Fin (trace.n_cmp_inst id))
    (input : Fin (program.toConcrete.toAbstract id).n_receive)
    (tag : (trace.ports id visit).receive input ⟨0,by omega⟩ = 2) :
    (trace.ports id visit).receive input ∈ statement.publicSend := by
  rcases sender_of_receive trace valid id visit input with boundary | ⟨sender,step,output,matched⟩
  · exact boundary
  · exact False.elim ((no_internal_rom policy inputs callers width noAxis noCoordinate trace valid sender step output)
      ((congrFun matched _).trans tag))

/-- ROM balance preserves read-once multiplicities: the trace consumes exactly
the public ROM multiset, rather than merely using rows from its support. -/
theorem rom_bus_exact {program : CheckedProgram} (policy : ProgramRomPolicy program)
    (inputs : CertifiedMaskInputs program) (callers : CertifiedCallers program)
    (width : 9 ≤ program.data.config.bus_words)
    {statement : AbstractPermCS.Statement (Message program.data.config.bus_words)}
    (noAxis : NoPublicCall (by omega) statement 79) (noCoordinate : NoPublicCall (by omega) statement 81)
    (trace : AbstractPermCS.Trace program.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies program.toConcrete.toAbstract statement trace)
    (noPublicReceive : statement.publicReceive = 0) :
    trace.internalReceives.filter (fun message => message ⟨0,by omega⟩ = 2) =
      statement.publicSend.filter (fun message => message ⟨0,by omega⟩ = 2) := by
  apply valid.readOnly_bus
  · intro id visit slot
    exact no_internal_rom policy inputs callers width noAxis noCoordinate trace valid id visit slot
  · rw [noPublicReceive]
    rfl

end RCSModel.Recursive.Components
