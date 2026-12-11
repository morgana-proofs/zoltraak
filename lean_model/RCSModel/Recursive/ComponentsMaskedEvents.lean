module

public import RCSModel.Recursive.ComponentsMaskData
public import RCSModel.Recursive.ComponentsCallers

/-! Checked scalar/header descriptions for every native masked event. The
zero-tag rule is independent of whether a component belongs to the root tree. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

structure CertifiedMaskedEvents (program : CheckedProgram) : Type where
  tags : CertifiedMaskTags program
  axisCount : tags.axis.component.sends.size = 13
  coordinateCount : tags.coordinate.component.sends.size = 3
  axisData : ∀ slot : Fin 13, EventDataRule tags.axis.component (Fin.cast axisCount.symm slot)
    (axisColumns slot) (axisTag slot)
  coordinateData : ∀ slot : Fin 3, EventDataRule tags.coordinate.component (Fin.cast coordinateCount.symm slot)
    #[2] (11+12*slot.val)

def certifyMaskedEvents (program : CheckedProgram) : Except String (CertifiedMaskedEvents program) := do
  let tags ← certifyMaskTags program
  if axisCount : tags.axis.component.sends.size = 13 then
    if coordinateCount : tags.coordinate.component.sends.size = 3 then
      let a := fun slot : Fin 13 => checkEventDataRule tags.axis.component (Fin.cast axisCount.symm slot)
        (axisColumns slot) (axisTag slot) (142+slot.val-9)
      let c := fun slot : Fin 3 => checkEventDataRule tags.coordinate.component (Fin.cast coordinateCount.symm slot)
        #[2] (11+12*slot.val) 0
      if av : ∀ slot, (a slot).isOk then
        if cv : ∀ slot, (c slot).isOk then
          let aa := fun slot => (a slot).toOption.get (by
            have h := av slot
            cases lookup : a slot <;> simp_all [Except.isOk,Except.toBool,Except.toOption])
          let cc := fun slot => (c slot).toOption.get (by
            have h := cv slot
            cases lookup : c slot <;> simp_all [Except.isOk,Except.toBool,Except.toOption])
          return ⟨tags,axisCount,coordinateCount,aa,cc⟩
        else throw "coordinate masked-event data changed"
      else throw "axis masked-event data changed"
    else throw "coordinate masked-event count changed"
  else throw "axis masked-event count changed"

def RogueFlags {bus} (width : 9 ≤ bus) (message : Message bus) : Prop :=
  (word_to_F128 (message ⟨4,by omega⟩) = 0 ∨
    word_to_F128 (message ⟨4,by omega⟩) = rogueFlag) ∧
  ∀ i : Fin 4, message ⟨5+i.val,by omega⟩ = 0

/-- Every actual tag-zero send of either native helper has this restricted
flag vector. This does not assume any flag invariant on its own receipt. -/
theorem EventDataRule.zero_tag_ports {component slot columns tag}
    (rule : EventDataRule component slot columns tag) (tagRule : TagRule component columns tag)
    (width : 9 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) component.sends.size component.receives.size)
    (valid : (component.toConcrete bus).toAbstract.relation ports)
    (tagZero : ports.send slot ⟨0,by omega⟩ = 0) : RogueFlags width (ports.send slot) := by
  obtain ⟨frame,_,holds,sent,_⟩ := valid
  have projection (word : Fin bus) :
      word_to_F128 (ports.send slot word) =
        evalWord (component.sends[slot].getD word.val zeroPort) frame.toField :=
    (congrFun sent (slot,word)).symm
  have zeroTag : evalWord (component.sends[slot].getD 0 zeroPort) frame.toField = 0 := by
    rw [← projection ⟨0,by omega⟩,tagZero]
    rfl
  have result := rule.zero_tag tagRule frame holds zeroTag
  constructor
  · have firstProjection : word_to_F128 (ports.send slot ⟨4,by omega⟩) =
        evalWord (component.sends[slot].getD 4 zeroPort) frame.toField := projection _
    rcases result.1 with zero | rogue
    · exact .inl (firstProjection.trans zero)
    · exact .inr (firstProjection.trans rogue)
  · intro i
    apply word_to_F128_injective
    have projected := projection ⟨5+i.val,by omega⟩
    exact projected.trans ((result.2 i).trans (show (0 : F128) = word_to_F128 0 from rfl))

theorem source_zero_tag_ports {program : CheckedProgram} {component : R1cs}
    (id : Fin program.toConcrete.n_components)
    (source : program.data.components[id.val]? = some (.r1cs component))
    {n : Nat} (count : component.sends.size = n) (columns : Fin n → Array Nat) (tag : Fin n → Nat)
    (tags : ∀ i, TagRule component (columns i) (tag i))
    (data : ∀ i, EventDataRule component (Fin.cast count.symm i) (columns i) (tag i))
    (width : 9 ≤ program.data.config.bus_words)
    (ports : AbstractPermCS.Ports (Message program.data.config.bus_words)
      (program.toConcrete.toAbstract id).n_send (program.toConcrete.toAbstract id).n_receive)
    (valid : (program.toConcrete.toAbstract id).relation ports)
    (slot : Fin (program.toConcrete.toAbstract id).n_send)
    (tagZero : ports.send slot ⟨0,by omega⟩ = 0) : RogueFlags width (ports.send slot) := by
  have identity : program.toConcrete.toAbstract id =
      (component.toConcrete program.data.config.bus_words).toAbstract := by
    unfold Program.toAbstract
    rw [program.component_eq id component source]
  let transferred := AbstractPermCS.Component.castPorts identity ports
  have localValid := AbstractPermCS.Component.castPorts_relation identity ports valid
  let mapped := Fin.cast (congrArg AbstractPermCS.Component.n_send identity) slot
  let compact := Fin.cast count mapped
  have preserved : transferred.send mapped = ports.send slot :=
    AbstractPermCS.Component.castPorts_send identity ports slot
  have localZero : transferred.send mapped ⟨0,by omega⟩ = 0 :=
    (congrFun preserved _).trans tagZero
  have rule : EventDataRule component mapped (columns compact) (tag compact) := data compact
  have result := rule.zero_tag_ports (tags compact) width transferred localValid localZero
  rw [preserved] at result
  exact result

theorem CertifiedMaskedEvents.native_zero_tag {program : CheckedProgram}
    (checked : CertifiedMaskedEvents program) (width : 9 ≤ program.data.config.bus_words)
    (id : Fin program.toConcrete.n_components) (native : id.val = 79 ∨ id.val = 81)
    (ports : AbstractPermCS.Ports (Message program.data.config.bus_words)
      (program.toConcrete.toAbstract id).n_send (program.toConcrete.toAbstract id).n_receive)
    (valid : (program.toConcrete.toAbstract id).relation ports)
    (slot : Fin (program.toConcrete.toAbstract id).n_send)
    (tagZero : ports.send slot ⟨0,by omega⟩ = 0) : RogueFlags width (ports.send slot) := by
  rcases native with axis | coordinate
  · have source : program.data.components[id.val]? = some (.r1cs checked.tags.axis.component) := by
      simpa only [axis] using checked.tags.axis.identity
    exact source_zero_tag_ports id source checked.axisCount axisColumns axisTag checked.tags.axisTags
      checked.axisData width ports valid slot tagZero
  · have source : program.data.components[id.val]? = some (.r1cs checked.tags.coordinate.component) := by
      simpa only [coordinate] using checked.tags.coordinate.identity
    exact source_zero_tag_ports id source checked.coordinateCount (fun _ => #[2]) (fun i => 11+12*i.val)
      checked.tags.coordinateTags checked.coordinateData width ports valid slot tagZero

end RCSModel.Recursive.Components
