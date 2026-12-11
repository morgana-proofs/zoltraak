module

public import RCSModel.Standalone.Layout
public import Statement.Verifier.RingSwitch

/-! Universal affine contraction, tiled witness authentication and the two fixed matrix decisions. -/

@[expose] public section

namespace RCSModel.Standalone

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open RCSModel.Accumulator (eqIndex)

structure GateResult where
  target : E
  instances : List E
  components : List E
  operands : Accumulator.Operands
  endpoints : List (LocalPoint × E)

def contract (s : Layout) (g : GateResult) :
    VerifierProgram (Accumulator.TensorClaim × LocalPoint × E) := do
  let x := s.key.inputBits
  let (check,v) ← sumcheck g.target 3 (List.replicate (1+x+s.key.componentBits) none)
  let source := check.take (1+x)
  let z := check.drop (1+x)
  let matrix ← VerifierProgram.readScalar
  let witness ← VerifierProgram.readScalar
  let a := source.headD 0
  let ordinary := source.drop 1
  VerifierProgram.require (v = matrix *
    ((1+a)*witness + a*eqIndex ordinary 0*s.support g.instances z))
  return (⟨s.key.programId,g.operands,source,g.components,z,matrix⟩, ⟨ordinary,g.instances,z⟩, witness)

/-- Open the ring-switched dense witness on the low word addresses of the WHIR stack.
The previously read out-of-domain claim is the second claim in the same opening. -/
def ringAndWhir (stack rate : Nat) (words slices : List E) (ood : StackClaim) : VerifierProgram Unit := do
  let (ringValue,ringWeight) ← ringSwitch words slices
  let claim : StackClaim := (fun x ↦ ringWeight (x.take words.length) * eqIndex (x.drop words.length) 0, ringValue)
  verifyStackedOpening stack rate [claim,ood]

/-- Tiling after the endpoint coefficients are fixed, through the final PCS opening. -/
def openWeighted (s : Layout) (r : LocalPoint) (value : E)
    (extra : List (LocalPoint × E × E)) (ood : StackClaim) : VerifierProgram Unit := do
  let target := value + sumE (extra.map fun (_,v,w) ↦ v*w)
  let (p,check) ← sumcheck target 3 (List.replicate (s.header.wordBits.toNat+6) none)
  let witness ← VerifierProgram.readScalar
  let low := p.take 6
  let words := p.drop 6
  let weight := indexMle low * s.initial .word r words + s.initial .bit r p +
    sumE (extra.map fun (q,_,w) ↦ w * s.initial .bit q p)
  VerifierProgram.require (check = weight * witness)
  let slices ← VerifierProgram.readScalars 64
  VerifierProgram.require (dot (eqKernel low) slices = witness)
  ringAndWhir s.stack s.statement.logInvRate.toNat words slices ood

/-- One shared sumcheck for the ordinary witness claim and the two Keccak endpoint claims. -/
def openTiled (s : Layout) (r : LocalPoint) (value : E) (endpoints : List (LocalPoint × E))
    (ood : StackClaim) : VerifierProgram Unit := do
  let extra ← endpoints.mapM fun (p,v) ↦ do return (p,v,← VerifierProgram.sampleChallenge)
  VerifierProgram.require (!s.header.tiles.isEmpty ∨ value = 0)
  VerifierProgram.require (s.header.tiles.any (·.view == .bit) ∨ extra.all (fun (_,v,_) ↦ v == 0))
  openWeighted s r value extra ood

/-- From a gate result to its sole remaining universal-matrix obligation. The tiling
opening authenticates the ordinary witness claim and the exceptional endpoints together. -/
def openGateWitness (s : Layout) (g : GateResult) (ood : StackClaim) :
    VerifierProgram Accumulator.TensorClaim := do
  let (q,r,v) ← contract s g
  openTiled s r v g.endpoints ood
  return q

/-- The callable Keccak receipt contributes a literal component identifier and the 50 state words. -/
def keccakEntries (id : Nat) : List Entry :=
  let tag := if id = 0 then [] else [⟨7,1,none,id,eOfNat id⟩]
  tag ++ ([(2,2048),(27,4096)] : List (Nat × Nat)).flatMap fun (row,start) ↦
    (List.range 1600).map fun i ↦ ⟨7,row+i/64,some (start+i),id,eOfNat (2^(i%64))⟩

def Key.allEntries (k : Key) : List Entry :=
  k.entries ++ k.components.zipIdx.flatMap fun (c,i) ↦ if c.keccak then keccakEntries i else []

def Entry.sourceIndex (e : Entry) : Nat := e.column.elim 1 (2*·)

def Key.matrix (k : Key) (point : List E) : E :=
  let row := (point.drop 3).take k.outputBits
  let rest := point.drop (3+k.outputBits)
  sumE (k.allEntries.map fun e ↦ e.coefficient * eqIndex (point.take 3) e.channel *
    eqIndex row e.row * eqIndex (rest.take (1+k.inputBits)) e.sourceIndex *
    eqIndex (rest.drop (1+k.inputBits)) e.component)

def Key.freshValue (k : Key) (q : Accumulator.TensorClaim) : E :=
  let n := (eqKernel q.operands.native).toArray
  let b := (eqKernel q.operands.boolean).toArray
  let slot := (eqKernel q.operands.slot).toArray
  let gammas := q.operands.gamma.toArray
  let comps := (List.zipWith (· * ·) (eqKernel q.gateComponents) (eqKernel q.sourceComponents)).toArray
  let stride := 2^(log2Ceil k.tupleWords)
  let scales := q.operands.scales.toArray
  k.allEntries.foldl (fun acc e ↦
    let i := e.channel.val
    let w := if i < 3 then n.getD e.row 0 else if i < 6 then b.getD e.row 0
      else gammas.getD (e.row%stride) 0 * slot.getD (e.row/stride) 0
    acc + e.coefficient * w * eqIndex q.source e.sourceIndex * comps.getD e.component 0 *
      scales.getD i 0) 0

def roundMatrix (point : List E) : E :=
  dot (keccakLinearTranspose ((eqKernel (point.take 11)).take 1600))
    ((eqKernel (point.drop 11)).take 1600)

end RCSModel.Standalone
