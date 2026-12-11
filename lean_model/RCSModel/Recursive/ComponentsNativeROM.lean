module

public import RCSModel.Recursive.ComponentsMaskInputs

/-! The two native transcript helpers cannot issue signer-ROM messages, even
when a satisfying trace contains disconnected native-event call cycles. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

theorem source_helper_excludes_tag {program : CheckedProgram} {component : R1cs} {callee flagCount n}
    (id : Fin program.toConcrete.n_components)
    (source : program.data.components[id.val]? = some (.r1cs component))
    (input : HelperInputRule component callee flagCount) (count : component.sends.size = n)
    (columns : Fin n → Array Nat) (tag : Fin n → Nat)
    (tags : ∀ i, TagRule component (columns i) (tag i))
    (data : ∀ i, EventDataRule component (Fin.cast count.symm i) (columns i) (tag i))
    (policy : ProgramCallerPolicy program callee.toUInt64 flagCount) (masked : CertifiedMaskedEvents program)
    (width : 9 ≤ program.data.config.bus_words) (countFits : flagCount ≤ 5)
    {statement : AbstractPermCS.Statement (Message program.data.config.bus_words)}
    (boundary : NoPublicCall (by omega) statement callee.toUInt64)
    (trace : AbstractPermCS.Trace program.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies program.toConcrete.toAbstract statement trace)
    (visit : Fin (trace.n_cmp_inst id)) (output : Fin (program.toConcrete.toAbstract id).n_send)
    (excludedTag : UInt64) (different : MaskExcludedTag excludedTag)
    (safe : ∀ (ports : AbstractPermCS.Ports (Message program.data.config.bus_words)
        component.sends.size component.receives.size) (frame : Frame (64*component.witnessWords)),
      (component.toConcrete program.data.config.bus_words).R.eval frame.toField =
        (fun (slot,word) => word_to_F128 (ports.receive slot word)) →
      (BinaryFlags (by omega : 4+flagCount ≤ program.data.config.bus_words) (ports.receive input.slot) ∨
        RogueFlags width (ports.receive input.slot)) →
      ∀ i, SmallFlag (nativeFormValue 0 (wordsOfFrame frame) (flagForm (columns i)))) :
    (trace.ports id visit).send output ⟨0,by omega⟩ ≠ excludedTag := by
  have identity : program.toConcrete.toAbstract id =
      (component.toConcrete program.data.config.bus_words).toAbstract := by
    unfold Program.toAbstract
    rw [program.component_eq id component source]
  let original := trace.ports id visit
  let transferred := AbstractPermCS.Component.castPorts identity original
  have localValid := AbstractPermCS.Component.castPorts_relation identity original (valid.1 id visit)
  let inputSlot := Fin.cast (congrArg AbstractPermCS.Component.n_receive identity).symm input.slot
  have receivePreserved : transferred.receive input.slot = original.receive inputSlot :=
    AbstractPermCS.Component.castPorts_receive identity original inputSlot
  have header := input.tag_key (by omega) transferred localValid
  have flags := helper_call_flags policy masked width countFits boundary trace valid id visit inputSlot
    ((congrFun receivePreserved _).symm.trans header.1)
    ((congrFun receivePreserved _).symm.trans header.2)
  rw [← receivePreserved] at flags
  obtain ⟨frame,_,holds,sent,received⟩ := localValid
  let mapped := Fin.cast (congrArg AbstractPermCS.Component.n_send identity) output
  let compact := Fin.cast count mapped
  have rule : EventDataRule component mapped (columns compact) (tag compact) := data compact
  have allowed := safe transferred frame received flags compact
  have tagEquation := (tags compact).equation frame holds
  rw [rule.scalar.prefixZero] at tagEquation
  have projected : evalWord (component.sends[mapped].getD 0 zeroPort) frame.toField =
      word_to_F128 (transferred.send mapped ⟨0,by omega⟩) := congrFun sent (mapped,⟨0,by omega⟩)
  have asRead := congrArg (fun source => evalWord source frame.toField) rule.tagWord
  have value : word_to_F128 (transferred.send mapped ⟨0,by omega⟩) =
      unusedField+deltaField*nativeFormValue 0 (wordsOfFrame frame) (flagForm (columns compact)) :=
    projected.symm.trans (asRead.trans ((witnessWord_nativeRead _ frame).trans tagEquation))
  have sendPreserved : transferred.send mapped = original.send output :=
    AbstractPermCS.Component.castPorts_send identity original output
  intro equal
  have encoded := congrArg word_to_F128 ((congrFun sendPreserved _).trans equal)
  exact mask_excludes_tag allowed different (value.symm.trans encoded)

theorem CertifiedMaskInputs.axis_no_rom {program : CheckedProgram}
    (checked : CertifiedMaskInputs program) (callers : CertifiedCallers program)
    (width : 9 ≤ program.data.config.bus_words)
    {statement : AbstractPermCS.Statement (Message program.data.config.bus_words)}
    (boundary : NoPublicCall (by omega) statement 79)
    (trace : AbstractPermCS.Trace program.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies program.toConcrete.toAbstract statement trace)
    (id : Fin program.toConcrete.n_components) (axis : id.val = 79)
    (visit : Fin (trace.n_cmp_inst id)) (output : Fin (program.toConcrete.toAbstract id).n_send) :
    (trace.ports id visit).send output ⟨0,by omega⟩ ≠ 2 := by
  have source : program.data.components[id.val]? = some (.r1cs checked.events.tags.axis.component) := by
    simpa only [axis] using checked.events.tags.axis.identity
  apply source_helper_excludes_tag id source checked.axis checked.events.axisCount axisColumns axisTag
    checked.events.tags.axisTags checked.events.axisData callers.axis checked.events width (by decide)
    boundary trace valid visit output 2 (by decide)
  intro ports frame received flags slot
  apply axis_small
  rcases flags with binary | rogue
  · exact .inl (checked.axis.binary width ports frame received binary)
  · exact .inr (checked.axis.axis_rogue width ports frame received rogue)

theorem CertifiedMaskInputs.coordinate_no_rom {program : CheckedProgram}
    (checked : CertifiedMaskInputs program) (callers : CertifiedCallers program)
    (width : 9 ≤ program.data.config.bus_words)
    {statement : AbstractPermCS.Statement (Message program.data.config.bus_words)}
    (boundary : NoPublicCall (by omega) statement 81)
    (trace : AbstractPermCS.Trace program.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies program.toConcrete.toAbstract statement trace)
    (id : Fin program.toConcrete.n_components) (coordinate : id.val = 81)
    (visit : Fin (trace.n_cmp_inst id)) (output : Fin (program.toConcrete.toAbstract id).n_send) :
    (trace.ports id visit).send output ⟨0,by omega⟩ ≠ 2 := by
  have source : program.data.components[id.val]? = some (.r1cs checked.events.tags.coordinate.component) := by
    simpa only [coordinate] using checked.events.tags.coordinate.identity
  apply source_helper_excludes_tag id source checked.coordinate checked.events.coordinateCount (fun _ => #[2])
    (fun i => 11+12*i.val) checked.events.tags.coordinateTags checked.events.coordinateData callers.coordinate
    checked.events width (by decide) boundary trace valid visit output 2 (by decide)
  intro ports frame received flags slot
  exact checked.coordinate.coordinate_small width ports frame received flags

end RCSModel.Recursive.Components
