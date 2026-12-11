module

public import RCSModel.Recursive.ComponentsArithmetic
public import RCSModel.XMSS.LoopRows

/-! Source certificates for the deployed child-intake start (30) and translated
signer-row step (31). Large hash-adapter ports remain in the bound source key. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production
open RCSModel.XMSS

def rowsTag : Nat := 3563323050723328850
def childPublicTag : Nat := 3561329661878420306
def publicRowTag : Nat := 3561340588057117522

def incrementRows (old next : Nat) : Array (Array BitForm) :=
  shiftedRows 1 #[{}, {}, ⟨true,#[old,next]⟩] ++
  shiftedRows 1 #[⟨true,#[next]⟩,⟨false,#[old,next]⟩,⟨true,#[old,old+1,next,next+1]⟩] ++
  shiftedRows 30 #[⟨false,#[next+1]⟩,⟨false,#[old+1,next+1]⟩,⟨false,#[old+1,old+2,next+1,next+2]⟩] ++
  shiftedRows 1 #[⟨false,#[next+31]⟩,⟨false,#[old+31,next+31]⟩,⟨false,#[old+31,next+31]⟩]

def intakeRow : R1cs where
  witnessWords := 13
  bitWords := 13
  boolean := shiftedRows 32 #[{}, {},⟨false,#[96]⟩] ++
    shiftedRows 32 #[{}, {},⟨false,#[736]⟩] ++ incrementRows 64 704 ++
    shiftedRows 32 #[{}, {},⟨false,#[160]⟩] ++
    shiftedRows 32 #[{}, {},⟨false,#[800]⟩] ++ incrementRows 128 768
  native := #[]
  sends := #[#[.constant publicRowTag,.witness 0,bitRange 64 32] ++
      ((List.range 8).map fun i => .witness (3+i)).toArray,
    #[.constant rowsTag,.witness 0,bitRange 704 32,bitRange 768 32]]
  receives := #[#[.constant rowsTag,.witness 0,bitRange 64 32,bitRange 128 32],
    #[.constant 2,bitRange 128 32] ++ ((List.range 8).map fun i => .witness (3+i)).toArray]

structure PortRule (ports : Array (Array PortWord)) (description : Array PortWord) : Type where
  slot : Fin ports.size
  shape : ports[slot] = description

def checkPortRule (ports : Array (Array PortWord)) (index : Nat) (description : Array PortWord) :
    Except String (PortRule ports description) :=
  if shape : ports[index]? = some description then
    let bound : index < ports.size := by
      obtain ⟨bound,_⟩ := Array.getElem_of_getElem? shape
      exact bound
    .ok ⟨⟨index,bound⟩,Option.some.inj ((Array.getElem?_eq_getElem bound).symm.trans shape)⟩
  else .error "child intake port description changed"

theorem PortRule.sent_projection {component : R1cs} {description}
    (rule : PortRule component.sends description)
    (ports : AbstractPermCS.Ports (Message bus) component.sends.size component.receives.size)
    (frame : Frame (64*component.witnessWords))
    (sent : (component.toConcrete bus).L.eval frame.toField =
      fun (slot,word) => word_to_F128 (ports.send slot word)) (word : Fin bus) :
    evalWord (description.getD word.val (.constant 0)) frame.toField =
      word_to_F128 (ports.send rule.slot word) := by
  have actual : evalWord (component.sends[rule.slot].getD word.val (.constant 0)) frame.toField =
      word_to_F128 (ports.send rule.slot word) := congrFun sent (rule.slot,word)
  exact (congrArg (fun p : Array PortWord => evalWord (p.getD word.val (.constant 0)) frame.toField) rule.shape).symm.trans actual

theorem PortRule.received_projection {component : R1cs} {description}
    (rule : PortRule component.receives description)
    (ports : AbstractPermCS.Ports (Message bus) component.sends.size component.receives.size)
    (frame : Frame (64*component.witnessWords))
    (received : (component.toConcrete bus).R.eval frame.toField =
      fun (slot,word) => word_to_F128 (ports.receive slot word)) (word : Fin bus) :
    evalWord (description.getD word.val (.constant 0)) frame.toField =
      word_to_F128 (ports.receive rule.slot word) := by
  have actual : evalWord (component.receives[rule.slot].getD word.val (.constant 0)) frame.toField =
      word_to_F128 (ports.receive rule.slot word) := congrFun received (rule.slot,word)
  exact (congrArg (fun p : Array PortWord => evalWord (p.getD word.val (.constant 0)) frame.toField) rule.shape).symm.trans actual

theorem PortRule.sent_constant {component : R1cs} {description}
    (rule : PortRule component.sends description)
    (ports : AbstractPermCS.Ports (Message bus) component.sends.size component.receives.size)
    (valid : (component.toConcrete bus).toAbstract.relation ports) (word : Fin bus) (value : Nat)
    (shape : description.getD word.val (.constant 0) = .constant value) :
    ports.send rule.slot word = value.toUInt64 :=
  RCSModel.XMSS.Production.sent_constant component ports valid rule.slot word value
    ((congrArg (fun p : Array PortWord => p.getD word.val (.constant 0)) rule.shape).trans shape)

theorem slice32_projection {wires} (frame : Frame wires) (start : Nat) (inside : start+32 ≤ wires)
    (word : UInt64) (projected : evalWord (bitRange start 32) frame.toField = word_to_F128 word) :
    word = sliceWord frame start 32 :=
  word_to_F128_injective (projected.symm.trans (bitRange_sliceWord frame start 32 (by decide) inside))

def intakeStartInput : Array PortWord :=
  #[.constant childInputTag,bitRange 0 32,bitRange 64 32,.witness 2,
    .witness 3,.witness 4,.witness 5,.witness 6]
def intakeStartFirst : Array PortWord := #[.constant rowsTag,.witness 2,.constant 0,bitRange 0 32]
def intakeStartLast : Array PortWord := #[.constant rowsTag,.witness 2,bitRange 448 32,bitRange 64 32]
def intakePublicPrefix : Array PortWord :=
  #[.constant childPublicTag,.witness 2,bitRange 448 32,.witness 3,.witness 4,.witness 5,.witness 6]
def intakeStartPublic : Array PortWord :=
  intakePublicPrefix ++
    ((List.range 134).map fun i => .witness (8+i)).toArray

theorem intakeStartPublic_prefix (i : Fin 7) :
    intakeStartPublic.getD i.val (.constant 0) = intakePublicPrefix.getD i.val (.constant 0) := by
  simp [intakeStartPublic,Array.getD_eq_getD_getElem?,Array.getElem?_append,
    show i.val < intakePublicPrefix.size from i.isLt]

structure CertifiedIntake (program : CheckedProgram) : Type where
  start : SourceComponent program 30
  row : program.data.components[31]? = some (.r1cs intakeRow)
  words : 8 ≤ start.component.witnessWords
  input : PortRule start.component.receives intakeStartInput
  first : PortRule start.component.sends intakeStartFirst
  last : PortRule start.component.receives intakeStartLast
  publicData : PortRule start.component.sends intakeStartPublic
  inputIndex : input.slot.val = 0
  firstIndex : first.slot.val = 14
  lastIndex : last.slot.val = 1
  publicIndex : publicData.slot.val = 26
  length : AddSlice start.component 32 (wordBitForm 0 32) (wordBitForm 448 32) (wordBitForm 64 32)
  index : AddSlice intakeRow 32 (wordBitForm 64 32) (constantBitForm 1) (wordBitForm 704 32)
  address : AddSlice intakeRow 32 (wordBitForm 128 32) (constantBitForm 1) (wordBitForm 768 32)

def certifyIntake (program : CheckedProgram) : Except String (CertifiedIntake program) := do
  let start ← sourceComponent program 30
  if row : program.data.components[31]? = some (.r1cs intakeRow) then
    if words : 8 ≤ start.component.witnessWords then
      let input ← checkPortRule start.component.receives 0 intakeStartInput
      let first ← checkPortRule start.component.sends 14 intakeStartFirst
      let last ← checkPortRule start.component.receives 1 intakeStartLast
      let publicData ← checkPortRule start.component.sends 26 intakeStartPublic
      if indices : input.slot.val = 0 ∧ first.slot.val = 14 ∧ last.slot.val = 1 ∧ publicData.slot.val = 26 then
        return ⟨start,row,words,input,first,last,publicData,
          indices.1,indices.2.1,indices.2.2.1,indices.2.2.2,
          ← checkAddSlice start.component 96 32 (wordBitForm 0 32) (wordBitForm 448 32) (wordBitForm 64 32),
          ← checkAddSlice intakeRow 64 32 (wordBitForm 64 32) (constantBitForm 1) (wordBitForm 704 32),
          ← checkAddSlice intakeRow 161 32 (wordBitForm 128 32) (constantBitForm 1) (wordBitForm 768 32)⟩
      else throw "child intake port positions changed"
    else throw "child intake witness is too short"
  else throw "child intake row descriptor changed"

end RCSModel.Recursive.Components
