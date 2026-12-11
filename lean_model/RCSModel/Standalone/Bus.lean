module

public import RCSModel.Standalone.Layout

/-! Public boundary factors and the radix-four permutation product argument. -/

@[expose] public section

namespace RCSModel.Standalone

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

abbrev VP := VerifierProgram

def query (width : Nat) : VP (List E) := do
  VerifierProgram.grindProofOfWork (grindingBits width)
  VerifierProgram.sampleChallenges width

def fingerprint (gamma : List E) (beta : E) (tag address : UInt64) (cell : List UInt64) : E :=
  beta + dot gamma ((tag :: address :: cell).map (fun w ↦ ofK (K.ofLane w)))

def Layout.boundary (s : Layout) (gamma : List E) (beta : E) : E × E :=
  let f := fingerprint gamma beta
  let p := s.statement
  let entry := f 0 s.key.entry.toUInt64 p.publicInput
  let ram := p.initialRam.zipIdx
  let sent := entry * prodE (ram.map fun (cell,i) ↦ f 1 i.toUInt64 cell) *
    prodE (p.readOnce.zipIdx.map fun (cell,i) ↦ f 2 i.toUInt64 cell)
  let received := prodE (ram.map fun (_,i) ↦
    let addr := i + (s.header.finalTimes.getD i 0).toNat * 2^32
    f 1 addr.toUInt64 (p.finalRam.getD i []))
  (sent, received)

def Layout.fingerprintDegree (s : Layout) : Nat :=
  let p := s.statement
  let cs := s.key.components.zip p.counts
  max (1+p.initialRam.length+p.readOnce.length+(cs.map (fun (c,n) ↦ c.sendSlots*n.toNat)).sum)
    (p.initialRam.length+(cs.map (fun (c,n) ↦ c.receiveSlots*n.toNat)).sum)

structure Frontier where
  point : List E
  beta : E
  gamma : List E
  mix : E
  value : E

def productRounds (remaining : Nat) (p vs : List E) : VP (List E × List E) := do
  if _hr : remaining = 0 then return (p,vs)
  let step := if remaining % 2 == 1 then 1 else 2
  let mix ← VerifierProgram.sampleChallenge
  let (x,v) ← sumcheck (polyEval vs mix) (2^step+1) (p.map some)
  let left ← VerifierProgram.readScalars (2^step)
  let right ← VerifierProgram.readScalars (2^step)
  VerifierProgram.require (v = prodE left + mix * prodE right)
  VerifierProgram.grindProofOfWork (grindingBits (step * (if remaining == step then 2 else 1)))
  let y ← VerifierProgram.sampleChallenges step
  productRounds (remaining-step) (y++x) [multilinearEval left y, multilinearEval right y]
termination_by remaining
decreasing_by split <;> omega

def frontier (s : Layout) : VP Frontier := do
  VerifierProgram.grindProofOfWork (grindingBits s.fingerprintDegree)
  let gamma ← VerifierProgram.sampleChallenges s.key.tupleWords
  let beta ← VerifierProgram.sampleChallenge
  let left ← VerifierProgram.readScalar
  let right ← VerifierProgram.readScalar
  let (sent,received) := s.boundary gamma beta
  VerifierProgram.require (left * sent = right * received)
  let (p,vs) ← productRounds (s.header.instanceBits.toNat+s.key.componentBits+(s.key.slotBits-1))
    [] [left,right]
  let mix ← VerifierProgram.sampleChallenge
  return ⟨p,beta,gamma,mix,polyEval vs mix⟩

end RCSModel.Standalone
