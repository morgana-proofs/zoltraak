module

public import RCSModel.Standalone.Bus
public import RCSModel.Standalone.Opening

/-! Shared transcript schedule for the three quadratic arguments and the base Keccak round.
Each active polynomial is sent before the common challenge is sampled. -/

@[expose] public section

namespace RCSModel.Standalone

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

inductive Axis where | instance | component | row deriving DecidableEq, Inhabited

structure Coordinate where
  axis : Axis
  gate : Bool := true
  product : Bool := true

def schedule (s : Layout) (low : Nat) : List Coordinate :=
  let slots := s.key.slotBits-1
  List.replicate (s.header.instanceBits.toNat-low) ⟨.instance,true,true⟩ ++
    List.replicate s.key.componentBits ⟨.component,true,true⟩ ++
    (List.range (max slots s.key.outputBits)).map fun i ↦ ⟨.row,i < s.key.outputBits,i < slots⟩

structure RoundState where
  pending : List Coordinate := []
  target : List E := []
  high : List E := []
  components : List E := []
  rows : List E := []
  advice : Option (List E) := none
  obligations : List Accumulator.RoundClaim := []

abbrev Checks := StateT RoundState VerifierProgram

def polynomial (claim : E) (degree : Nat) : VerifierProgram (List E) := do
  let c ← VerifierProgram.readScalar
  let tail ← VerifierProgram.readScalars (degree-1)
  return c :: (claim + sumE tail) :: tail

/-- An inactive polynomial keeps its claim and sends no coefficients. -/
def commonRound (chi : Option (E × Option E)) : Checks (E × E) := do
  let state ← get
  let coord := state.pending.head?
  let active := coord.elim [false,false,false] (fun c ↦ [c.gate,c.gate,c.product])
  let polys ← (active.zip state.target).mapM fun (live,v) ↦
    if live then liftM (m := VerifierProgram) (polynomial v 3) else pure []
  let chiMessage ← match chi with
    | none => do
      liftM (VerifierProgram.grindProofOfWork (grindingBits 3))
      pure []
    | some (v,eq) => liftM (sumcheckRoundPoly (if eq.isSome then 3 else 4) v eq)
  let r ← liftM VerifierProgram.sampleChallenge
  if let some next := coord then
    let target := (polys.zip state.target).map fun (p,v) ↦ if p.isEmpty then v else polyEval p r
    let state := { state with pending := state.pending.drop 1, target }
    set (match next.axis with
      | .instance => {state with high := state.high ++ [r]}
      | .component => {state with components := state.components ++ [r]}
      | .row => {state with rows := state.rows ++ [r]})
  return (r,polyEval chiMessage r)

def drawChi (coupled packFirst wire : Bool) (v : E) (eq : Option E) : Checks (E × E) := do
  if !coupled || packFirst then
    let p ← liftM (sumcheckRoundPoly (if eq.isSome then 3 else 4) v eq)
    let r ← liftM VerifierProgram.sampleChallenge
    return (r,polyEval p r)
  if wire then
    let state ← get
    for _ in state.pending.takeWhile (fun c ↦ c.axis != .row) do
      let _ ← commonRound none
  commonRound (some (v,eq))

/-- Three claims folded at each low RMFE coordinate, in transcript order. -/
structure LowClaims (α : Type) where
  native : α
  boolean : α
  bus : α

def lowMessages (v : LowClaims E) : VerifierProgram (LowClaims (List E)) := do
  let n ← polynomial v.native 3
  let b ← polynomial v.boolean 2
  let p ← polynomial v.bus 3
  return ⟨n,b,p⟩

def LowClaims.evaluate (polys : LowClaims (List E)) (r : E) : LowClaims E :=
  ⟨polyEval polys.native r,polyEval polys.boolean r,polyEval polys.bus r⟩

def lowRounds : Nat → List E → LowClaims E → VerifierProgram (List E × LowClaims E)
  | 0, point, values => pure (point,values)
  | n+1, point, values => do
    let polys ← lowMessages values
    VerifierProgram.grindProofOfWork (grindingBits 3)
    let r ← VerifierProgram.sampleChallenge
    lowRounds n (point++[r]) (polys.evaluate r)

def sharedLow := lowRounds 4 []

end RCSModel.Standalone
