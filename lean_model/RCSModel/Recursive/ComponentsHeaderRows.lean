module

public import RCSModel.Recursive.ComponentsIntakeSegment

/-! The deployed child-header row consumer (38) forwards each authenticated
signer row both to the verifier boundary and to its nine serialization edges. -/

@[expose] public section
set_option maxRecDepth 2048
set_option maxHeartbeats 1000000
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

def headerWordTag : Nat := 7237970109779886930
def headerBoundaryTag : Nat := 7236850772482409298

def headerRowInput : Array PortWord := #[.constant publicRowTag,.witness 2,bitRange 0 32] ++
  ((List.range 8).map fun i => .witness (3+i)).toArray
def headerRowBoundary : Array PortWord := #[.constant headerBoundaryTag,.witness 2,.constant 2,bitRange 0 32] ++
  ((List.range 8).map fun i => .witness (3+i)).toArray
def headerRowWord (i : Fin 9) : Array PortWord :=
  #[.constant headerWordTag,.witness 2,.witness (12+i.val),
    .witness (if i.val < 8 then 13+i.val else 11),
    if i.val = 0 then .constant 8 else .witness (2+i.val)]

structure CertifiedHeaderRows (program : CheckedProgram) where
  source : SourceComponent program 38
  input : PortRule source.component.receives headerRowInput
  boundary : PortRule source.component.sends headerRowBoundary
  word : ∀ i : Fin 9, PortRule source.component.sends (headerRowWord i)
  inputIndex : input.slot.val = 0
  receivers : ProgramReceiverPolicy program publicRowTag.toUInt64 [(38,0)]

def certifyHeaderRows (program : CheckedProgram) : Except String (CertifiedHeaderRows program) := do
  let source ← sourceComponent program 38
  let input ← checkPortRule source.component.receives 0 headerRowInput
  let boundary ← checkPortRule source.component.sends 9 headerRowBoundary
  let checks := fun i : Fin 9 => checkPortRule source.component.sends i.val (headerRowWord i)
  if valid : ∀ i, (checks i).isOk then
    if inputIndex : input.slot.val = 0 then
      let words := fun i => (checks i).toOption.get (by
        have h := valid i
        cases lookup : checks i <;> simp_all [Except.isOk,Except.toBool,Except.toOption])
      return ⟨source,input,boundary,words,inputIndex,
        ← checkProgramReceivers program publicRowTag.toUInt64 [(38,0)]⟩
    else throw "child-header row receipt position changed"
  else throw "child-header serialization word ports changed"

theorem header_row_boundary {program} (checked : CertifiedHeaderRows program) (width : 12 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) checked.source.component.sends.size checked.source.component.receives.size)
    (valid : (checked.source.component.toConcrete bus).toAbstract.relation ports) :
    ports.send checked.boundary.slot ⟨0,by omega⟩ = headerBoundaryTag.toUInt64 ∧
    ports.send checked.boundary.slot ⟨2,by omega⟩ = 2 ∧
    ports.send checked.boundary.slot ⟨1,by omega⟩ = ports.receive checked.input.slot ⟨1,by omega⟩ ∧
    ∀ i : Fin 9, ports.send checked.boundary.slot ⟨3+i.val,by omega⟩ =
      ports.receive checked.input.slot ⟨2+i.val,by omega⟩ := by
  have original := valid
  obtain ⟨frame,_,_,sent,received⟩ := valid
  have output := checked.boundary.sent_projection (component := checked.source.component) ports frame sent
  have input := checked.input.received_projection (component := checked.source.component) ports frame received
  refine ⟨checked.boundary.sent_constant (component := checked.source.component) ports
    original _ headerBoundaryTag (by rfl),?_,?_,?_⟩
  · exact checked.boundary.sent_constant (component := checked.source.component) ports
      original _ 2 (by rfl)
  · have same : headerRowBoundary.getD 1 (.constant 0) = headerRowInput.getD 1 (.constant 0) := by
      simp [headerRowBoundary,headerRowInput,Array.getD_eq_getD_getElem?,Array.getElem?_append]
    exact word_to_F128_injective ((output ⟨1,by omega⟩).symm.trans
      ((congrArg (fun word => evalWord word frame.toField) same).trans (input ⟨1,by omega⟩)))
  · intro i
    have same : headerRowBoundary.getD (3+i.val) (.constant 0) = headerRowInput.getD (2+i.val) (.constant 0) := by
      fin_cases i <;> simp [headerRowBoundary,headerRowInput,Array.getD_eq_getD_getElem?,Array.getElem?_append]
    exact word_to_F128_injective ((output ⟨3+i.val,by omega⟩).symm.trans
      ((congrArg (fun word => evalWord word frame.toField) same).trans (input ⟨2+i.val,by omega⟩)))

/-- The serialization emits length eight followed by the eight received words;
its nine edges form a contiguous chain and retain the same child ordinal. -/
theorem header_row_serialization {program} (checked : CertifiedHeaderRows program) (width : 11 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) checked.source.component.sends.size checked.source.component.receives.size)
    (valid : (checked.source.component.toConcrete bus).toAbstract.relation ports) :
    ports.send (checked.word ⟨0,by decide⟩).slot ⟨4,by omega⟩ = 8 ∧
    (∀ i : Fin 8, ports.send (checked.word ⟨1+i.val,by omega⟩).slot ⟨4,by omega⟩ =
      ports.receive checked.input.slot ⟨3+i.val,by omega⟩) ∧
    (∀ i : Fin 9, ports.send (checked.word i).slot ⟨1,by omega⟩ = ports.receive checked.input.slot ⟨1,by omega⟩) ∧
    (∀ i : Fin 8, ports.send (checked.word ⟨i.val,by omega⟩).slot ⟨3,by omega⟩ =
      ports.send (checked.word ⟨1+i.val,by omega⟩).slot ⟨2,by omega⟩) := by
  have original := valid
  obtain ⟨frame,_,_,sent,received⟩ := valid
  have output (i : Fin 9) := (checked.word i).sent_projection (component := checked.source.component) ports frame sent
  have input := checked.input.received_projection (component := checked.source.component) ports frame received
  refine ⟨(checked.word ⟨0,by decide⟩).sent_constant (component := checked.source.component) ports original _ 8 rfl,?_,?_,?_⟩
  · intro i
    have same : (headerRowWord ⟨1+i.val,by omega⟩).getD 4 (.constant 0) =
        headerRowInput.getD (3+i.val) (.constant 0) := by
      fin_cases i <;> simp [headerRowWord,headerRowInput,Array.getD_eq_getD_getElem?,Array.getElem?_append]
    exact word_to_F128_injective ((output ⟨1+i.val,by omega⟩ ⟨4,by omega⟩).symm.trans
      ((congrArg (fun word => evalWord word frame.toField) same).trans (input ⟨3+i.val,by omega⟩)))
  · intro i
    exact word_to_F128_injective ((output i ⟨1,by omega⟩).symm.trans (input ⟨1,by omega⟩))
  · intro i
    have same : (headerRowWord ⟨i.val,by omega⟩).getD 3 (.constant 0) =
        (headerRowWord ⟨1+i.val,by omega⟩).getD 2 (.constant 0) := by
      simp [headerRowWord,i.isLt,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    exact word_to_F128_injective ((output ⟨i.val,by omega⟩ ⟨3,by omega⟩).symm.trans
      ((congrArg (fun word => evalWord word frame.toField) same).trans (output ⟨1+i.val,by omega⟩ ⟨2,by omega⟩)))

end RCSModel.Recursive.Components
