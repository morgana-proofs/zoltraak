module

public import RCSModel.Recursive.ComponentsNativeROM

/-! The native-helper tag argument separates every internal protocol bus from
masked events, not only the signer-ROM tag. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

theorem CertifiedMaskInputs.native_excludes_tag {program : CheckedProgram}
    (checked : CertifiedMaskInputs program) (callers : CertifiedCallers program)
    (width : 9 ≤ program.data.config.bus_words)
    {statement : AbstractPermCS.Statement (Message program.data.config.bus_words)}
    (noAxis : NoPublicCall (by omega) statement 79) (noCoordinate : NoPublicCall (by omega) statement 81)
    (trace : AbstractPermCS.Trace program.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies program.toConcrete.toAbstract statement trace)
    (id : Fin program.toConcrete.n_components) (native : id.val = 79 ∨ id.val = 81)
    (visit : Fin (trace.n_cmp_inst id)) (output : Fin (program.toConcrete.toAbstract id).n_send)
    (tag : UInt64) (different : MaskExcludedTag tag) :
    (trace.ports id visit).send output ⟨0,by omega⟩ ≠ tag := by
  rcases native with axis | coordinate
  · have source : program.data.components[id.val]? = some (.r1cs checked.events.tags.axis.component) := by
      simpa only [axis] using checked.events.tags.axis.identity
    apply source_helper_excludes_tag id source checked.axis checked.events.axisCount axisColumns axisTag
      checked.events.tags.axisTags checked.events.axisData callers.axis checked.events width (by decide)
      noAxis trace valid visit output tag different
    intro ports frame received flags slot
    apply axis_small
    rcases flags with binary | rogue
    · exact .inl (checked.axis.binary width ports frame received binary)
    · exact .inr (checked.axis.axis_rogue width ports frame received rogue)
  · have source : program.data.components[id.val]? = some (.r1cs checked.events.tags.coordinate.component) := by
      simpa only [coordinate] using checked.events.tags.coordinate.identity
    apply source_helper_excludes_tag id source checked.coordinate checked.events.coordinateCount (fun _ => #[2])
      (fun i => 11+12*i.val) checked.events.tags.coordinateTags checked.events.coordinateData callers.coordinate
      checked.events width (by decide) noCoordinate trace valid visit output tag different
    intro ports frame received flags slot
    exact checked.coordinate.coordinate_small width ports frame received flags

end RCSModel.Recursive.Components
