module

public import Statement.Verifier.Keccak
public import Statement.Verifier.RingSwitch
public import Statement.Verifier.Whir

/-!
# The extracted RCS execution verifier

Rust specializes the verifier to the public program, statement and layout. Its arithmetic
instructions address field elements in emission order. Reads, challenges and checks remain
in the program, so a single extraction describes its decision on every proof byte string.
The transcript, ring switch and WHIR are the pinned LeanVM definitions.
-/

@[expose] public section

namespace RCSModel.Verifier

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier

/-- The names and tuple arities are the interface with `src/verifier/extract/mod.rs`. -/
inductive Instruction where
  | literal : Nat → Nat → Instruction
  | add : Nat → Nat → Instruction
  | mul : Nat → Nat → Instruction
  | eqKernel : List Nat → Instruction
  | dot : List Nat → List Nat → Instruction
  | mle : List Nat → List Nat → Instruction
  | keccakTranspose : List Nat → Instruction
  | read | sample
  | grind : Nat → Instruction
  | check : Nat → Nat → String → Instruction
  | roundPoly : Nat → Nat → Option Nat → Instruction
  | commitStack : Nat → Nat → Instruction
  | readOod : Nat → Instruction
  | openStack : Nat → Nat → List Nat → List Nat → Instruction
  deriving Inhabited

/-- The two digests bind the same Fiat–Shamir seed as the Rust verifier. -/
structure ExtractedVerifier where
  version : Nat
  programId : Digest256
  publicDigest : Digest256
  instructions : List Instruction

namespace Machine

structure Registers where
  values : Array E := #[]
  ood : Option StackClaim := none

def Registers.get (s : Registers) (i : Nat) : VerifierProgram E :=
  liftOption s.values[i]?

def Registers.getMany (s : Registers) (indices : List Nat) : VerifierProgram (List E) :=
  liftOption (indices.mapM fun i ↦ s.values[i]?)

def Registers.push (s : Registers) (v : E) : Registers :=
  { s with values := s.values.push v }

def Registers.append (s : Registers) (vs : List E) : Registers :=
  { s with values := vs.foldl Array.push s.values }

/-- The witness occupies the prefix of the committed stack. Its remaining coordinates
select zero, giving the product of `1 + r` on the suffix of the opening point. -/
def openWitness (stack rate : Nat) (point slices : List E) (ood : StackClaim) :
    VerifierProgram Unit := do
  VerifierProgram.require (slices.length = 64 ∧ point.length ≤ stack)
  let (target, weight) ← ringSwitch point slices
  let padded : StackClaim := (fun x ↦ weight (x.take point.length) *
    prodE ((x.drop point.length).map (1 + ·)), target)
  verifyStackedOpening stack rate [padded, ood]

def step (lanes : Nat) (s : Registers) : Instruction → VerifierProgram Registers
  | .literal lo hi => do
    VerifierProgram.require (lo < 2^64 ∧ hi < 2^64)
    return s.push (E.ofLimbs (K.ofBits lo) (K.ofBits hi))
  | .add a b => do return s.push ((← s.get a) + (← s.get b))
  | .mul a b => do return s.push ((← s.get a) * (← s.get b))
  | .eqKernel point => do return s.append (eqKernel (← s.getMany point))
  | .dot a b => do
    VerifierProgram.require (a.length = b.length)
    return s.push (dot (← s.getMany a) (← s.getMany b))
  | .mle table point => do
    VerifierProgram.require (table.length = 2^point.length)
    return s.push (multilinearEval (← s.getMany table) (← s.getMany point))
  | .keccakTranspose weights => do
    VerifierProgram.require (weights.length = 1600)
    return s.append (keccakLinearTranspose (← s.getMany weights))
  | .read => do return s.push (← VerifierProgram.readScalar)
  | .sample => do return s.push (← VerifierProgram.sampleChallenge)
  | .grind bits => do VerifierProgram.grindProofOfWork bits; return s
  | .check a b _ => do
    VerifierProgram.require ((← s.get a) = (← s.get b))
    return s
  | .roundPoly count claim equality => do
    VerifierProgram.require (2 ≤ count)
    let factor ← equality.mapM s.get
    return s.append (← sumcheckRoundPoly count (← s.get claim) factor)
  | .commitStack stack rate => do commitStack stack rate lanes; return s
  | .readOod stack => do return { s with ood := some (← readOod stack) }
  | .openStack stack rate words slices => do
    openWitness stack rate (← s.getMany words) (← s.getMany slices) (← liftOption s.ood)
    return { s with ood := none }

def evalInstructions (lanes : Nat) : List Instruction → Registers → VerifierProgram Unit
  | [], _ => pure ()
  | op :: rest, s => do evalInstructions lanes rest (← step lanes s op)

end Machine

/-- The extracted verifier as a LeanVM `VerifierProgram`. The last proof byte supplies
the number of transmitted words per level-zero Merkle row (between one and 64). -/
def ExtractedVerifier.program (v : ExtractedVerifier) (lanes : Nat) : VerifierProgram Unit := do
  VerifierProgram.require (v.version = 1 ∧ 1 ≤ lanes ∧ lanes ≤ 2^Whir.initialFold)
  Machine.evalInstructions lanes v.instructions {}

/-- Full byte-level decision. The transcript authenticates openings at the back of the
proof and checks that its front and back readers meet. -/
def ExtractedVerifier.verifyWith {m : Type → Type} [Monad m]
    (π : KeccakState → m KeccakState) (v : ExtractedVerifier) (proof : Proof) : m Bool := do
  let some lanes := proof.getLast? | return false
  let seed ← π (seedInput v.programId v.publicDigest)
  runProof π (v.program lanes.toNat) seed proof.dropLast

def ExtractedVerifier.verify (v : ExtractedVerifier) (proof : Proof) : Bool :=
  v.verifyWith (m := Id) keccakF1600 proof

end RCSModel.Verifier
end
