module

public import RCSModel.Recursive.ComponentsHeaderRows
public import RCSModel.XMSS.SpongeAbsorption

/-! The 17-word Keccak rate block in the recursive header verifier (43).
Its input lane 16 carries the last-block padding flag in bit 63. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

def headerHashTag : Nat := 7526466503321011026

def headerLastForms := Array.ofFn fun bit : Fin 64 ↦
  if bit.val = 63 then (⟨false,#[0,1215,3967]⟩ : BitForm)
  else ⟨false,#[1152+bit.val,3904+bit.val]⟩

def headerBlockLane (i : Fin 25) : PortWord :=
  if i.val < 16 then xorWords (2+i.val) (45+i.val)
  else if i.val = 16 then .affine headerLastForms
  else .witness (2+i.val)

def headerBlockWord (i : Fin 17) : Array PortWord :=
  #[.constant headerWordTag,.witness 1,.witness (27+i.val),.witness (28+i.val),.witness (45+i.val)]

def headerBlock : R1cs where
  witnessWords := 108
  bitWords := 1
  boolean := Array.ofFn fun i : Fin 63 ↦ zeroRow (1+i.val)
  native := Array.ofFn fun i : Fin 21 ↦ #[
    {constant := (1,0),terms := #[(0,(1,0))]},wordForm (129+i.val),wordForm (150+i.val)]
  sends := #[#[.constant 0,.constant 19] ++ Array.ofFn headerBlockLane ++
      Array.ofFn (fun i : Fin 25 ↦ PortWord.witness (62+i.val)),
    #[.constant headerHashTag,.witness 1,bitRange 0 1,.witness 44] ++
      Array.ofFn fun i : Fin 25 ↦ PortWord.witness (if i.val<4 then 62+i.val else 83+i.val)]
  receives := #[#[.constant headerHashTag,.witness 1,.constant 0,.witness 27] ++
    Array.ofFn (fun i : Fin 25 ↦ PortWord.witness (2+i.val))] ++ Array.ofFn headerBlockWord

def headerWordReceivers : AllowedReceivers := (List.range 17).map fun i ↦ (43,1+i)

structure CertifiedHeaderBlock (source : CheckedProgram) where
  descriptor : source.data.components[43]? = some (.r1cs headerBlock)
  wordReceivers : ProgramReceiverPolicy source headerWordTag.toUInt64 headerWordReceivers
  hashReceivers : ProgramReceiverPolicy source headerHashTag.toUInt64 [(37,2),(43,0)]

def certifyHeaderBlock (source : CheckedProgram) : Except String (CertifiedHeaderBlock source) := do
  if descriptor : source.data.components[43]? = some (.r1cs headerBlock) then
    return ⟨descriptor,← checkProgramReceivers source headerWordTag.toUInt64 headerWordReceivers,
      ← checkProgramReceivers source headerHashTag.toUInt64 [(37,2),(43,0)]⟩
  else throw "recursive header block descriptor changed"

def blockWordSlot (i : Fin 17) : Fin headerBlock.receives.size := ⟨1+i.val,by change 1+i.val < 18; omega⟩

private theorem matching_word_slot {id slot : Nat} (member : (id,slot) ∈ headerWordReceivers) :
    id = 43 ∧ ∃ i : Fin 17, slot = 1+i.val := by
  obtain ⟨j,inside,pair⟩ := List.mem_map.mp member
  exact ⟨(congrArg Prod.fst pair).symm,⟨j,List.mem_range.mp inside⟩,(congrArg Prod.snd pair).symm⟩

/-- An actual WORD emission reaches one of the 17 rate positions of a locally
satisfying header block in the trace. -/
theorem header_block_of_word {source : CheckedProgram} (c : CertifiedHeaderBlock source)
    (width : 1 ≤ source.data.config.bus_words)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace)
    (boundary : statement.publicReceive = 0) (message : Message source.data.config.bus_words)
    (sent : TraceSent trace message) (tag : message ⟨0,by omega⟩ = headerWordTag.toUInt64) :
    ∃ (i : Fin 17) (p : AbstractPermCS.Ports (Message source.data.config.bus_words) 2 18),
      (headerBlock.toConcrete source.data.config.bus_words).toAbstract.relation p ∧
      p.receive (blockWordSlot i) = message ∧
      (∀ o, TraceSent trace (p.send o)) ∧ ∀ k, TraceReceived trace (p.receive k) := by
  obtain ⟨sender,step,output,sm⟩ := sent
  obtain ⟨id,visit,input,matched⟩ := receive_of_send trace valid boundary sender step output
  rw [sm] at matched
  obtain ⟨idEq,lane,pos⟩ := matching_word_slot (c.wordReceivers.allowed width id
    (trace.ports id visit) (valid.1 id visit) input ((congrFun matched _).trans tag))
  have sourceRow : source.data.components[id.val]? = some (.r1cs headerBlock) := by
    simpa only [idEq] using c.descriptor
  have component : source.toConcrete.toAbstract id =
      (headerBlock.toConcrete source.data.config.bus_words).toAbstract := by
    unfold Program.toAbstract
    rw [source.component_eq id headerBlock sourceRow]
  let p := AbstractPermCS.Component.castPorts component (trace.ports id visit)
  have ok := AbstractPermCS.Component.castPorts_relation component (trace.ports id visit) (valid.1 id visit)
  have castSlot : Fin.cast (congrArg AbstractPermCS.Component.n_receive component) input = blockWordSlot lane := Fin.ext pos
  have received := AbstractPermCS.Component.castPorts_receive component (trace.ports id visit) input
  rw [castSlot] at received
  refine ⟨lane,p,ok,received.trans matched,?_,?_⟩
  · intro o
    exact ⟨id,visit,Fin.cast (congrArg AbstractPermCS.Component.n_send component).symm o,rfl⟩
  · intro k
    exact ⟨id,visit,Fin.cast (congrArg AbstractPermCS.Component.n_receive component).symm k,rfl⟩

end RCSModel.Recursive.Components
