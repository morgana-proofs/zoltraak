module

public import RCSModel.Recursive.ComponentsMaskedEvents
public import RCSModel.Recursive.ComponentsTrace
public import RCSModel.Extraction.RecursiveStatement

/-! Activation provenance is recovered by one balanced-message lookup. The
native collision branch already restricts its outgoing flags, so no rootedness
or induction over potentially disconnected call cycles is required. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

def BinaryFlags {bus count} (width : 4+count ≤ bus) (message : Message bus) : Prop :=
  ∀ i : Fin count, message ⟨4+i.val,by omega⟩ = 0 ∨ message ⟨4+i.val,by omega⟩ = 1

theorem R1csCallerPolicy.classify {component id callee count}
    (policy : R1csCallerPolicy component id callee count) (width : 4+count ≤ bus)
    (header : 2 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) component.sends.size component.receives.size)
    (valid : (component.toConcrete bus).toAbstract.relation ports)
    (slot : Fin component.sends.size) (tag : ports.send slot ⟨0,by omega⟩ = 0)
    (key : ports.send slot ⟨1,by omega⟩ = callee) :
    BinaryFlags width (ports.send slot) ∨ id = 79 ∨ id = 81 := by
  obtain ⟨frame,_,_,sent,_⟩ := valid
  have projection (word : Fin bus) :
      evalWord (component.sends[slot].getD word.val (.constant 0)) frame.toField =
        word_to_F128 (ports.send slot word) := congrFun sent (slot,word)
  cases policy slot with
  | excluded excluded =>
      cases excluded with
      | tag excluded =>
          exact False.elim ((excluded.sound frame _ (projection ⟨0,by omega⟩)) tag)
      | key excluded =>
          exact False.elim ((excluded.sound frame _ (projection ⟨1,by omega⟩)) key)
  | boolean flags =>
      left
      intro i
      exact (flags i).sound frame _ (projection ⟨4+i.val,by omega⟩)
  | native identity => exact .inr identity

theorem ProgramCallerPolicy.classify {program : CheckedProgram} {callee count}
    (policy : ProgramCallerPolicy program callee count) (width : 4+count ≤ program.data.config.bus_words)
    (header : 2 ≤ program.data.config.bus_words)
    (id : Fin program.toConcrete.n_components)
    (ports : AbstractPermCS.Ports (Message program.data.config.bus_words)
      (program.toConcrete.toAbstract id).n_send (program.toConcrete.toAbstract id).n_receive)
    (valid : (program.toConcrete.toAbstract id).relation ports)
    (slot : Fin (program.toConcrete.toAbstract id).n_send)
    (tag : ports.send slot ⟨0,by omega⟩ = 0)
    (key : ports.send slot ⟨1,by omega⟩ = callee) :
    BinaryFlags width (ports.send slot) ∨ id.val = 79 ∨ id.val = 81 := by
  have bound : id.val < program.data.components.size := id.isLt
  have certificate : ComponentCallerPolicy program.data.components[id.val] id.val callee count := policy id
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
    have typed : R1csCallerPolicy component id.val callee count := by
      simpa only [ComponentCallerPolicy,raw] using certificate
    let adjusted := Fin.cast (congrArg AbstractPermCS.Component.n_send identity) slot
    have preserved : transferred.send adjusted = ports.send slot :=
      AbstractPermCS.Component.castPorts_send identity ports slot
    have result := typed.classify width header transferred localValid adjusted
      ((congrFun preserved _).trans tag) ((congrFun preserved _).trans key)
    rw [preserved] at result
    exact result
  | keccak =>
    have source : program.data.components[id.val]? = some .keccak :=
      (Array.getElem?_eq_getElem bound).trans (congrArg some raw)
    obtain ⟨fits,component⟩ := program.component_eq_keccak id source
    have countZero : (program.toConcrete.toAbstract id).n_send = 0 := by
      unfold Program.toAbstract
      rw [component]
      rfl
    exact Fin.elim0 (Fin.cast countZero slot)

theorem sender_of_receive {Msg : Type} {n : Nat} {program : AbstractPermCS.Program Msg n}
    {statement : AbstractPermCS.Statement Msg} (trace : AbstractPermCS.Trace program)
    (valid : AbstractPermCS.Satisfies program statement trace) (component : Fin n)
    (visit : Fin (trace.n_cmp_inst component)) (port : Fin (program component).n_receive) :
    (trace.ports component visit).receive port ∈ statement.publicSend ∨
      ∃ previous previousVisit output, (trace.ports previous previousVisit).send output =
        (trace.ports component visit).receive port := by
  let message := (trace.ports component visit).receive port
  have localMember : message ∈ (∑ c, ∑ i, ∑ p, ({(trace.ports c i).receive p} : Multiset Msg)) := by
    simp only [Multiset.mem_sum,Finset.mem_univ,true_and,Multiset.mem_singleton]
    exact ⟨component,visit,port,rfl⟩
  have member : message ∈ statement.publicReceive +
      (∑ c, ∑ i, ∑ p, ({(trace.ports c i).receive p} : Multiset Msg)) :=
    Multiset.mem_add.mpr (.inr localMember)
  rw [← valid.2] at member
  rcases Multiset.mem_add.mp member with boundary | sent
  · exact .inl boundary
  · right
    simpa only [Multiset.mem_sum,Finset.mem_univ,true_and,Multiset.mem_singleton,eq_comm] using sent

/-- A public boundary cannot originate an internal helper call. -/
def NoPublicCall {bus} (header : 2 ≤ bus) (statement : AbstractPermCS.Statement (Message bus))
    (callee : UInt64) : Prop :=
  ∀ message ∈ statement.publicSend, message ⟨0,by omega⟩ = 0 → message ⟨1,by omega⟩ = callee → False

theorem RecursiveStatement.noPublicCall {dimension bus} (statement : RecursiveStatement dimension)
    (header : 2 ≤ bus) (entry callee : UInt64) (different : entry ≠ callee)
    (domain : LeanVM.Protocol.Digest256) :
    NoPublicCall header (statement.boundary bus entry domain) callee := by
  intro message member tag key
  change message ∈ Multiset.ofList (_ :: _) at member
  rw [Multiset.mem_coe] at member
  rcases List.mem_cons.mp member with same | other
  · subst message
    exact different key
  · obtain ⟨row,_,same⟩ := List.mem_map.mp other
    subst message
    have impossible : (2 : UInt64) = 0 := tag
    exact (by decide : (2 : UInt64) ≠ 0) impossible

theorem helper_call_flags {program : CheckedProgram} {callee count}
    (policy : ProgramCallerPolicy program callee count) (masked : CertifiedMaskedEvents program)
    (width : 9 ≤ program.data.config.bus_words) (countFits : count ≤ 5)
    {statement : AbstractPermCS.Statement (Message program.data.config.bus_words)}
    (boundary : NoPublicCall (by omega) statement callee)
    (trace : AbstractPermCS.Trace program.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies program.toConcrete.toAbstract statement trace)
    (id : Fin program.toConcrete.n_components) (visit : Fin (trace.n_cmp_inst id))
    (slot : Fin (program.toConcrete.toAbstract id).n_receive)
    (tag : (trace.ports id visit).receive slot ⟨0,by omega⟩ = 0)
    (key : (trace.ports id visit).receive slot ⟨1,by omega⟩ = callee) :
    BinaryFlags (by omega : 4+count ≤ program.data.config.bus_words) ((trace.ports id visit).receive slot) ∨
      RogueFlags width ((trace.ports id visit).receive slot) := by
  rcases sender_of_receive trace valid id visit slot with publicMember | ⟨sender,step,output,matched⟩
  · exact False.elim (boundary _ publicMember tag key)
  · have sendTag := (congrFun matched ⟨0,by omega⟩).trans tag
    have sendKey := (congrFun matched ⟨1,by omega⟩).trans key
    have classified := policy.classify (by omega) (by omega) sender (trace.ports sender step)
      (valid.1 sender step) output sendTag sendKey
    rcases classified with binary | native
    · left; rwa [matched] at binary
    · right
      have result := masked.native_zero_tag width sender native (trace.ports sender step)
        (valid.1 sender step) output sendTag
      rwa [matched] at result

end RCSModel.Recursive.Components
