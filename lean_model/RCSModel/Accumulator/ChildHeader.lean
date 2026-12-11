module

public import RCSModel.Accumulator.PublicPrefix

/-! The universal public parser uses the same shape-fixed scalar groups as the
actual child claim records. Only the child count and round-presence flag select loops. -/
@[expose] public section
namespace RCSModel.Accumulator.PublicPrefix

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open TensorSemantics RomSpec

def readOperands (s : Shape) : VerifierProgram Operands := do
  let native ← VerifierProgram.readScalars s.outputBits
  let boolean ← VerifierProgram.readScalars s.outputBits
  let slot ← VerifierProgram.readScalars (max s.slotBits 1)
  let gamma ← VerifierProgram.readScalars s.tupleWords
  let scales ← VerifierProgram.readScalars 8
  return ⟨native,boolean,slot,gamma,scales⟩

def encodeOperands (o : Operands) : List E := o.native++o.boolean++o.slot++o.gamma++o.scales

theorem read_operands (s : Shape) (o : Operands) (native : o.native.length = s.outputBits)
    (boolean : o.boolean.length = s.outputBits) (slot : o.slot.length = max s.slotBits 1)
    (gamma : o.gamma.length = s.tupleWords) (scales : o.scales.length = 8) :
    ReadTrace (readOperands s) (encodeOperands o) o := by
  simpa only [readOperands,encodeOperands,List.append_assoc,List.append_nil] using
    (read_scalars o.native s.outputBits native).bind (fun native ↦ do
      let boolean ← VerifierProgram.readScalars s.outputBits
      let slot ← VerifierProgram.readScalars (max s.slotBits 1)
      let gamma ← VerifierProgram.readScalars s.tupleWords
      let scales ← VerifierProgram.readScalars 8
      return (⟨native,boolean,slot,gamma,scales⟩ : Operands))
      ((read_scalars o.boolean s.outputBits boolean).bind _
        ((read_scalars o.slot (max s.slotBits 1) slot).bind _
          ((read_scalars o.gamma s.tupleWords gamma).bind _
            ((read_scalars o.scales 8 scales).map (fun scales ↦ (⟨o.native,o.boolean,o.slot,o.gamma,scales⟩ : Operands))))))

def readFresh (s : Shape) : VerifierProgram TensorClaim := do
  let operands ← readOperands s
  let source ← VerifierProgram.readScalars (1+s.inputBits)
  let gateComponents ← VerifierProgram.readScalars s.componentBits
  let sourceComponents ← VerifierProgram.readScalars s.componentBits
  let value ← VerifierProgram.readScalar
  return ⟨s.programId,operands,source,gateComponents,sourceComponents,value⟩

def encodeFresh (q : TensorClaim) : List E :=
  encodeOperands q.operands++q.source++q.gateComponents++q.sourceComponents++[q.value]

theorem read_fresh (s : Shape) (q : TensorClaim) (program : q.programId = s.programId)
    (dimensions : TensorDimensions s q) (scales : q.operands.scales.length = 8) :
    ReadTrace (readFresh s) (encodeFresh q) q := by
  cases q with
  | mk id operands source gateComponents sourceComponents value =>
    simp only at program
    subst id
    simpa only [readFresh,encodeFresh,List.append_assoc,List.append_nil] using
      (read_operands s operands dimensions.native dimensions.boolean dimensions.slot dimensions.gamma scales).bind
        (fun operands ↦ do
          let source ← VerifierProgram.readScalars (1+s.inputBits)
          let gateComponents ← VerifierProgram.readScalars s.componentBits
          let sourceComponents ← VerifierProgram.readScalars s.componentBits
          let value ← VerifierProgram.readScalar
          return (⟨s.programId,operands,source,gateComponents,sourceComponents,value⟩ : TensorClaim))
        ((read_scalars source _ dimensions.source).bind _
          ((read_scalars gateComponents _ dimensions.gateComponents).bind _
            ((read_scalars sourceComponents _ dimensions.sourceComponents).bind _
              ((read_scalar value).map (fun value ↦ (⟨s.programId,operands,source,gateComponents,sourceComponents,value⟩ : TensorClaim))))))

def roundFlag (rounds : List RoundClaim) : E := if rounds = [] then 0 else 1

def readChild (s : Shape) : VerifierProgram FoldChild := do
  let inherited ← readPoint s s.tensorBits
  let fresh ← readFresh s
  let keccak ← readPoint s matrixBits
  let flag ← VerifierProgram.readScalar
  (if flag = 0 then (.ret [] : VerifierProgram (List RoundClaim)) else readMany readRound 12).bind
    (fun rounds ↦ .ret ⟨⟨inherited,keccak.point,keccak.value⟩,fresh,rounds⟩)

def encodeChild (s : Shape) (child : FoldChild) : List E :=
  encodePoint child.inherited.tensor++encodeFresh child.fresh++
    encodePoint ⟨s.programId,child.inherited.keccakPoint,child.inherited.keccakValue⟩++
      [roundFlag child.keccak]++child.keccak.flatMap encodeRound

theorem read_child (s : Shape) (child : FoldChild) (well : child.WellFormed s) :
    ReadTrace (readChild s) (encodeChild s child) child := by
  have rounds : ReadTrace
      (if roundFlag child.keccak = 0 then .ret [] else readMany readRound 12)
      (child.keccak.flatMap encodeRound) child.keccak := by
    by_cases empty : child.keccak = []
    · simp only [roundFlag,empty,ite_true,List.flatMap_nil]
      exact .ret []
    · have length : child.keccak.length = 12 := by
        rcases well.2.2.2.2.2.2.2.2.2.2.2.2.1 with h | h
        · exact False.elim (empty (List.length_eq_zero_iff.mp h))
        · exact h
      simp only [roundFlag,empty,ite_false,one_ne_zero]
      rw [← length]
      exact read_many readRound encodeRound child.keccak (fun q member ↦
        read_round q (well.2.2.2.2.2.2.2.2.2.2.2.2.2 q member).1 (well.2.2.2.2.2.2.2.2.2.2.2.2.2 q member).2)
  simpa only [readChild,encodeChild,List.append_assoc,List.append_nil] using
    (read_point s s.tensorBits child.inherited.tensor well.1 well.2.2.1).bind
      (fun inherited ↦ do
        let fresh ← readFresh s
        let keccak ← readPoint s matrixBits
        let flag ← VerifierProgram.readScalar
        (if flag = 0 then (.ret [] : VerifierProgram (List RoundClaim)) else readMany readRound 12).bind
          (fun rounds ↦ .ret (⟨⟨inherited,keccak.point,keccak.value⟩,fresh,rounds⟩ : FoldChild)))
      ((read_fresh s child.fresh well.2.1 (dimensions_of_wellFormed s child well)
        well.2.2.2.2.2.2.2.2.1).bind _
        ((read_point s matrixBits ⟨s.programId,child.inherited.keccakPoint,child.inherited.keccakValue⟩ rfl well.2.2.2.1).bind _
          ((read_scalar (roundFlag child.keccak)).bind _ (rounds.map (fun rounds ↦ (⟨child.inherited,child.fresh,rounds⟩ : FoldChild))))))

def readChildren (s : Shape) : VerifierProgram (List FoldChild) := do
  let count ← VerifierProgram.readScalar
  readMany (readChild s) (decodeCount count)

def encodeChildren (s : Shape) (children : List FoldChild) : List E :=
  encodeCount children.length::children.flatMap (encodeChild s)

theorem read_children (s : Shape) (children : List FoldChild) (bound : children.length < UInt64.size)
    (well : ∀ child ∈ children, child.WellFormed s) :
    ReadTrace (readChildren s) (encodeChildren s children) children := by
  unfold readChildren
  refine (read_scalar (encodeCount children.length)).bind _ ?_
  rw [decode_encodeCount children.length bound]
  exact read_many (readChild s) (encodeChild s) children (fun child member ↦ read_child s child (well child member))

end RCSModel.Accumulator.PublicPrefix
end
