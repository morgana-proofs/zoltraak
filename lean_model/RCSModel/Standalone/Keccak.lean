module

public import RCSModel.Standalone.Rounds

/-! The two twelve-round Keccak segments share their committed midpoint.
Deferred mode records one fixed linear-map obligation for each nontrivial transpose. -/

@[expose] public section

namespace RCSModel.Standalone

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open RCSModel.Accumulator (eqIndex)

def projection (mu coeffs : List E) : E :=
  sumE ((List.range productBits).map fun b ↦
    sumE ((mu.zip rmfeProject).filterMap fun (v,mask) ↦
      if mask.testBit b then some v else none) * coeffs.getD b 0)

structure ChiClaim where
  value : E
  mu : List E
  pack : List E
  output : List E
  beta : Option E

def ChiClaim.weights (c : ChiClaim) : List E :=
  let lanes := (eqKernel (c.output.drop 6)).toArray
  let bits := eqKernel (c.output.take 6)
  let raw := (List.range 25).flatMap fun j ↦
    let l := lanes.getD j 0
    let weight := c.beta.elim l fun b ↦ l + b *
      (lanes.getD (keccakAlong (64*j) 4 / 64) 0 + b * lanes.getD (keccakAlong (64*j) 3 / 64) 0)
    bits.map (weight * ·)
  if c.beta.isSome then keccakLinearTranspose raw else raw

def ChiClaim.iota (weights : List E) (depth : Nat) (half : E) : E :=
  let atDepth := fun d ↦ sumE ((weights.take 64).zipIdx.filterMap fun (w,b) ↦
    if (keccakRC.getD d 0).toNat.testBit b then some w else none)
  atDepth depth + half * (atDepth depth + atDepth (depth+12))

def ChiClaim.project (c : ChiClaim) (weights input : List E) : Checks E := do
  let ordinary := fun _ : Unit ↦ dot weights ((eqKernel input).take 1600)
  let some beta := c.beta | return ordinary ()
  let state : RoundState ← get
  let v ← match state.advice with
    | none => pure (ordinary ())
    | some [] => liftM (VerifierProgram.fail : VerifierProgram E)
    | some (x :: _) => pure x
  set ({state with
    advice := state.advice.map (·.drop 1)
    obligations := state.obligations ++ [⟨c.output,beta,input,v⟩]} : RoundState)
  return v

def chiRound (count depth : Nat) (coupled : Bool) (c : ChiClaim) : Checks ChiClaim := do
  let coeff ← liftM (VerifierProgram.readScalars productBits)
  let h := c.pack.headD 0
  let high := c.pack.drop 1
  let active := sumE c.mu * liveWeight high (count/16) +
    eqIndex high (count/16) * sumE (c.mu.take (count%16))
  let weights := c.weights
  liftM (VerifierProgram.require (projection c.mu coeff + ChiClaim.iota weights depth h * active = c.value))
  liftM (VerifierProgram.grindProofOfWork (grindingBits (productBits-1)))
  let xi ← liftM VerifierProgram.sampleChallenge
  let mu := keccakInstanceWeights xi
  let mut v := polyEval coeff xi
  let mut pack := []
  for (eq,i) in c.pack.zipIdx do
    let (r,w) ← drawChi coupled (i == 0) false v (some eq)
    pack := pack ++ [r]
    v := w
  let mut localPt := []
  for _ in List.range 11 do
    let (r,w) ← drawChi coupled false true v none
    localPt := localPt ++ [r]
    v := w
  let a ← liftM VerifierProgram.readScalar
  let b ← liftM VerifierProgram.readScalar
  let d ← liftM VerifierProgram.readScalar
  let m ← c.project weights localPt
  liftM (VerifierProgram.require (v = m * (sumE mu * a + (sumE mu + b) * d)))
  liftM (VerifierProgram.grindProofOfWork (grindingBits 2))
  let beta ← liftM VerifierProgram.sampleChallenge
  return ⟨a+beta*(b+beta*d),mu,pack,localPt,some beta⟩

def statePoint (s : Layout) (id : Nat) (instancePt wire : List E) (half : E) (endPoint : Bool) :
    LocalPoint :=
  let a := wire ++ (if endPoint then [0,half] else [1+half,0])
  ⟨a ++ List.replicate (s.key.inputBits-a.length) 0,
    instancePt ++ List.replicate (s.header.instanceBits.toNat-instancePt.length) 0,
    selectorPoint id s.key.componentBits⟩

structure Prefix where
  id : Nat
  count : Nat
  output : LocalPoint × E
  claim : ChiClaim

def readPrefix (s : Layout) : Checks (Option Prefix) := do
  let some ((_,count),id) := (s.key.components.zip s.statement.counts).zipIdx.find?
      (fun ((c,n),_) ↦ c.keccak && n != 0) | return none
  let n := count.toNat
  let y := log2Ceil n
  let q ← liftM (query (y+1+11))
  let inst := q.take y
  let half := q.getD y 0
  let wire := q.drop (y+1)
  let out ← liftM VerifierProgram.readScalar
  let m := eqKernel (inst.take 4)
  let first : ChiClaim := ⟨out,m ++ List.replicate (16-m.length) 0,half :: inst.drop 4,wire,none⟩
  let last ← (List.range 11).reverse.foldlM (fun c d ↦ chiRound n (d+1) false c) first
  return some ⟨id,n,(statePoint s id inst wire half true,out),last⟩

def base (s : Layout) (p : Prefix) : Checks (List (LocalPoint × E)) := do
  let c ← chiRound p.count 0 true p.claim
  let n := min 4 (log2Ceil p.count)
  let (point,v) ← liftM (sumcheck c.value 3 (List.replicate (n+11) none))
  let low := point.take n
  let wire := point.drop n
  let input ← liftM VerifierProgram.readScalar
  let m ← c.project c.weights wire
  liftM (VerifierProgram.require (v = multilinearEval (c.mu.take (2^n)) low * m * input))
  return [p.output,(statePoint s p.id (low++c.pack.drop 1) wire (c.pack.headD 0) false,input)]

end RCSModel.Standalone
