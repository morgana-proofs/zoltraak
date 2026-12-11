module

public import RCSModel.Standalone.Keccak
public import RCSModel.Standalone.GateBatch

/-! Standalone tiled execution verifier. The child verifier returns conditional matrix claims;
the ordinary verifier evaluates its tensor claim and all Keccak projections locally. -/

@[expose] public section

namespace RCSModel.Standalone

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open RCSModel.Accumulator (eqIndex)

def packedStart (q : LocalPoint) : VerifierProgram (E × List E × E) := do
  let coeff ← VerifierProgram.readScalars productBits
  VerifierProgram.require (projection (eqKernel (q.y.take 4)) coeff = 0)
  VerifierProgram.grindProofOfWork (grindingBits (productBits-1))
  let xi ← VerifierProgram.sampleChallenge
  let mu := keccakInstanceWeights xi
  return (polyEval coeff xi,mu,sumE mu)

/-- Drain the remaining shared coordinates and open the three terminal row claims. -/
def finishGates (s : Layout) (f : Frontier) (tau q : LocalPoint) (low : Nat)
    (endpoints : List (LocalPoint × E)) (kappa : E) (mu : List E) : Checks GateResult := do
  for _ in (← get).pending do
    let _ ← commonRound none
  let st ← get
  let an := st.rows.take s.key.outputBits
  let slot := st.rows.take (s.key.slotBits-1)
  let bitEq := eqEval q.a an * eqEval (q.y.drop low) st.high * eqEval q.z st.components
  liftM (finishRows s f tau st an slot endpoints bitEq kappa mu)

def gates (s : Layout) (pre : Option Prefix) : Checks GateResult := do
  let a := s.key.outputBits
  let y := s.header.instanceBits.toNat
  let z := s.key.componentBits
  let tau := LocalPoint.split (← liftM (query (a+y+z))) a y
  let q := LocalPoint.split (← liftM (query (a+y+z))) a y
  let low := if s.key.rmfe then 4 else 0
  let (start,mu,kappa) ← if s.key.rmfe then liftM (packedStart q) else pure (0,[],1)
  let f ← liftM (frontier s)
  modify fun st ↦ {st with target := [0,start,f.value], pending := schedule s low}
  let endpoints ← match pre with
    | none => pure []
    | some p => do
      if !s.key.rmfe then
        for _ in List.range (min y 4) do
          let _ ← commonRound none
      base s p
  finishGates s f tau q low endpoints kappa mu

structure Obligations where
  tensor : Accumulator.TensorClaim
  keccak : List Accumulator.RoundClaim

/-- Advice stays outside the child transcript. Every consumed entry records a fixed-matrix
obligation for the parent's folding transcript. -/
def reduce (s : Layout) (lanes : Nat) (advice : Option (List E)) : VerifierProgram Obligations := do
  VerifierProgram.require (s.valid ∧ 1 ≤ lanes ∧ lanes ≤ 64)
  commitStack s.stack s.statement.logInvRate.toNat lanes
  let ood ← readOod s.stack
  let (pre,st) ← readPrefix s {advice}
  let (g,st) ← gates s pre st
  let q ← openGateWitness s g ood
  VerifierProgram.require (st.advice.elim true List.isEmpty)
  return ⟨q,st.obligations⟩

def verifyProgram (s : Layout) (lanes : Nat) : VerifierProgram Unit := do
  let o ← reduce s lanes none
  VerifierProgram.require (s.key.freshValue o.tensor = o.tensor.value)

/-- Run the verifier with the same permutation for header hashing, transcript and Merkle reads. -/
def verifyWith {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (s : Layout)
    (proof : Proof) : m Bool := do
  let some lanes := proof.getLast? | return false
  let digest ← KeccakHash.keccak256With π s.bytes
  let seed ← π (seedInput s.key.programId digest)
  runProof π (verifyProgram s lanes.toNat) seed proof.dropLast

def verify (s : Layout) (proof : Proof) : Bool := verifyWith (m := Id) keccakF1600 s proof

/-- Child verification uses both the front and back reader before releasing the obligations. -/
def deferWith {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (s : Layout)
    (proof : Proof) (advice : List E) : m (Option Obligations) := do
  let some lanes := proof.getLast? | return none
  let digest ← KeccakHash.keccak256With π s.bytes
  let seed ← π (seedInput s.key.programId digest)
  let some (o,last) ← run π (reduce s lanes.toNat (some advice))
    ⟨⟨seed,[],none⟩,proof.dropLast,[],{}⟩ | return none
  return if last.proof.isEmpty then some o else none

end RCSModel.Standalone
