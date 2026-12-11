module

public import RCSModel.Recursive.ComponentsMaskRanges

/-! Native activation input words are tied to the actual balanced call receipt,
including padded words; they are not inferred from the honest interpreter. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

structure HelperInputRule (component : R1cs) (callee count : Nat) : Type where
  slot : Fin component.receives.size
  tag : component.receives[slot].getD 0 zeroPort = .constant 0
  key : component.receives[slot].getD 1 zeroPort = .constant callee
  flags : ∀ i : Fin count, component.receives[slot].getD (4+i.val) zeroPort = .witness (2+i.val)

def checkHelperInputRule (component : R1cs) (callee count : Nat) :
    Except String (HelperInputRule component callee count) := do
  if nonempty : 0 < component.receives.size then
    let slot : Fin component.receives.size := ⟨0,nonempty⟩
    if shape : component.receives[slot].getD 0 zeroPort = .constant 0 ∧
        component.receives[slot].getD 1 zeroPort = .constant callee ∧
        ∀ i : Fin count, component.receives[slot].getD (4+i.val) zeroPort = .witness (2+i.val) then
      return ⟨slot,shape.1,shape.2.1,shape.2.2⟩
    else throw "native helper call receipt changed"
  else throw "native helper call receipt missing"

theorem HelperInputRule.tag_key {component callee count} (rule : HelperInputRule component callee count)
    (width : 2 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) component.sends.size component.receives.size)
    (valid : (component.toConcrete bus).toAbstract.relation ports) :
    ports.receive rule.slot ⟨0,by omega⟩ = 0 ∧
      ports.receive rule.slot ⟨1,by omega⟩ = callee.toUInt64 := by
  exact ⟨received_constant component ports valid rule.slot _ 0 rule.tag,
    received_constant component ports valid rule.slot _ callee rule.key⟩

theorem HelperInputRule.projection {component callee count} (rule : HelperInputRule component callee count)
    (width : 4+count ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) component.sends.size component.receives.size)
    (frame : Frame (64*component.witnessWords))
    (received : (component.toConcrete bus).R.eval frame.toField =
      fun (slot,word) => word_to_F128 (ports.receive slot word)) (i : Fin count) :
    readNative 0 (wordsOfFrame frame) (2+i.val) =
      word_to_F128 (ports.receive rule.slot ⟨4+i.val,by omega⟩) := by
  have projected : evalWord (component.receives[rule.slot].getD (4+i.val) zeroPort) frame.toField =
      word_to_F128 (ports.receive rule.slot ⟨4+i.val,by omega⟩) :=
    congrFun received (rule.slot,⟨4+i.val,by omega⟩)
  exact (witnessWord_nativeRead (2+i.val) frame).symm.trans
    ((congrArg (fun source => evalWord source frame.toField) (rule.flags i)).symm.trans projected)

theorem HelperInputRule.binary {component callee count} (rule : HelperInputRule component callee count)
    (width : 4+count ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) component.sends.size component.receives.size)
    (frame : Frame (64*component.witnessWords))
    (received : (component.toConcrete bus).R.eval frame.toField =
      fun (slot,word) => word_to_F128 (ports.receive slot word))
    (binary : BinaryFlags width (ports.receive rule.slot)) : NativeBinaryFlags (wordsOfFrame frame) count := by
  intro i
  rw [rule.projection width ports frame received i]
  rcases binary i with zero | one
  · left; rw [zero]; rfl
  · right; rw [one]; rfl

theorem HelperInputRule.axis_rogue {component} (rule : HelperInputRule component 79 5)
    (width : 9 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) component.sends.size component.receives.size)
    (frame : Frame (64*component.witnessWords))
    (received : (component.toConcrete bus).R.eval frame.toField =
      fun (slot,word) => word_to_F128 (ports.receive slot word))
    (rogue : RogueFlags width (ports.receive rule.slot)) : NativeRogueFlags (wordsOfFrame frame) := by
  constructor
  · have projected := rule.projection width ports frame received ⟨0,by decide⟩
    exact Or.imp (fun zero => projected.trans zero) (fun rho => projected.trans rho) rogue.1
  · intro i
    have projected := rule.projection width ports frame received ⟨1+i.val,by omega⟩
    simp only [← Nat.add_assoc,Nat.reduceAdd] at projected
    have zero := rogue.2 i
    have embedded := congrArg word_to_F128 zero
    simpa only [Nat.add_assoc,Nat.reduceAdd,show word_to_F128 (0 : UInt64) = 0 from rfl] using
      projected.trans embedded

theorem HelperInputRule.coordinate_small {component} (rule : HelperInputRule component 81 1)
    (width : 9 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) component.sends.size component.receives.size)
    (frame : Frame (64*component.witnessWords))
    (received : (component.toConcrete bus).R.eval frame.toField =
      fun (slot,word) => word_to_F128 (ports.receive slot word))
    (flags : BinaryFlags (by omega : 4+1 ≤ bus) (ports.receive rule.slot) ∨ RogueFlags width (ports.receive rule.slot)) :
    SmallFlag (nativeFormValue 0 (wordsOfFrame frame) (flagForm #[2])) := by
  have singleton : nativeFormValue 0 (wordsOfFrame frame) (flagForm #[2]) =
      readNative 0 (wordsOfFrame frame) 2 := by rw [flagForm_eval]; simp
  rw [singleton]
  rcases flags with binary | rogue
  · exact (rule.binary (by omega) ports frame received binary ⟨0,by decide⟩).small
  · have projected := rule.projection (by omega) ports frame received ⟨0,by decide⟩
    rcases rogue.1 with zero | rho
    · exact .inl (projected.trans zero)
    · exact .inr (.inr (projected.trans rho))

structure CertifiedMaskInputs (program : CheckedProgram) where
  events : CertifiedMaskedEvents program
  axis : HelperInputRule events.tags.axis.component 79 5
  coordinate : HelperInputRule events.tags.coordinate.component 81 1

def certifyMaskInputs (program : CheckedProgram) : Except String (CertifiedMaskInputs program) := do
  let events ← certifyMaskedEvents program
  return ⟨events,← checkHelperInputRule events.tags.axis.component 79 5,
    ← checkHelperInputRule events.tags.coordinate.component 81 1⟩

end RCSModel.Recursive.Components
