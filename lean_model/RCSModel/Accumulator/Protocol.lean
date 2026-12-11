module

public import Statement.Verifier.Keccak
public import RCSModel.R1CSKeccakPermCS.WordEncoding

/-!
# The standalone two-matrix accumulator

This is the transcript-level reduction implemented by `Verifier::fold_children`.
Its output carries one point claim on the program tensor and one on the Keccak
linear matrix. Matrix evaluation belongs to the receiver of these obligations.
-/

@[expose] public section

namespace RCSModel.Accumulator

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash

structure Shape where
  programId : Digest256
  inputBits : Nat
  outputBits : Nat
  componentBits : Nat
  tupleWords : Nat
  slotBits : Nat

def Shape.tensorBits (s : Shape) : Nat := 4 + s.outputBits + s.inputBits + s.componentBits

def wireBits : Nat := 11

def matrixBits : Nat := 2 * wireBits

structure PointClaim where
  programId : Digest256
  point : List E
  value : E

structure MatrixPair where
  tensor : PointClaim
  keccakPoint : List E
  keccakValue : E

structure Operands where
  native : List E
  boolean : List E
  slot : List E
  gamma : List E
  scales : List E

structure TensorClaim where
  programId : Digest256
  operands : Operands
  source : List E
  gateComponents : List E
  sourceComponents : List E
  value : E

structure RoundClaim where
  output : List E
  beta : E
  input : List E
  value : E

structure FoldChild where
  inherited : MatrixPair
  fresh : TensorClaim
  keccak : List RoundClaim

/-- The same source-record order used by Rust's `FoldChild::records`. -/
def FoldChild.records (child : FoldChild) : List (Nat × List E) :=
  let q := child.fresh
  [(0, child.inherited.tensor.point ++ [child.inherited.tensor.value]),
   (1, q.operands.native ++ q.operands.boolean ++ q.operands.slot ++ q.operands.gamma ++
       q.operands.scales ++ q.source ++ q.gateComponents ++ q.sourceComponents ++ [q.value]),
   (2, child.inherited.keccakPoint ++ [child.inherited.keccakValue])] ++
  child.keccak.map fun k ↦ (3, k.output ++ [k.beta] ++ k.input ++ [k.value])

def FoldChild.values (child : FoldChild) : List E :=
  [child.inherited.tensor.value, child.fresh.value, child.inherited.keccakValue] ++
  child.keccak.map (·.value)

def FoldChild.arity (child : FoldChild) : Nat := 3 + child.keccak.length

/-- Validate every length that Rust fixes through arrays or the prepared key. -/
def FoldChild.WellFormed (s : Shape) (child : FoldChild) : Prop :=
  child.inherited.tensor.programId = s.programId ∧ child.fresh.programId = s.programId ∧
  child.inherited.tensor.point.length = s.tensorBits ∧
  child.inherited.keccakPoint.length = matrixBits ∧
  child.fresh.operands.native.length = s.outputBits ∧
  child.fresh.operands.boolean.length = s.outputBits ∧
  child.fresh.operands.slot.length = max s.slotBits 1 ∧
  child.fresh.operands.gamma.length = s.tupleWords ∧
  child.fresh.operands.scales.length = 8 ∧
  child.fresh.source.length = 1 + s.inputBits ∧
  child.fresh.gateComponents.length = s.componentBits ∧
  child.fresh.sourceComponents.length = s.componentBits ∧
  (child.keccak.length = 0 ∨ child.keccak.length = 12) ∧
  ∀ k ∈ child.keccak, k.output.length = wireBits ∧ k.input.length = wireBits

instance (s : Shape) (child : FoldChild) : Decidable (child.WellFormed s) :=
  inferInstanceAs (Decidable (_ ∧ _))

def foldSeed : UInt64 := 0x31646c6f66534352

def foldLink : UInt64 := 0x316b6e696c534352

def foldRecord : UInt64 := 0x3130636572534352

variable {m : Type → Type} [Monad m]

/-- Record hashing and transcript seeding use the same supplied permutation. -/
def hashWordsWith (π : KeccakState → m KeccakState) (words : List UInt64) : m Digest256 :=
  keccak256With π (words.flatMap wordBytes)

def recordDigestWith (π : KeccakState → m KeccakState) (kind : Nat) (data : List E) :
    m Digest256 :=
  hashWordsWith π ([foldRecord, kind.toUInt64, data.length.toUInt64] ++
    data.flatMap fun x ↦ [(x.limb 0).lane, (x.limb 1).lane])

def foldDigestWith (π : KeccakState → m KeccakState) (s : Shape) (children : List FoldChild) :
    m Digest256 := do
  let seed ← hashWordsWith π ([foldSeed] ++ s.programId.toList ++ [children.length.toUInt64])
  children.foldlM (fun digest child ↦ child.records.foldlM (fun digest record ↦ do
    let encoded ← recordDigestWith π record.1 record.2
    hashWordsWith π ([foldLink] ++ digest.toList ++ encoded.toList)) digest) seed

/-- Equality at an integer index, low coordinate first, including zero padding. -/
def eqIndex (point : List E) (index : Nat) : E :=
  prodE (point.zipIdx.map fun (r, bit) ↦ if index.testBit bit then r else 1 + r)

/-- The component selector shared by the gate and source reductions. -/
def triple (a b c : List E) : E :=
  prodE ((a.zip b).zip c |>.map fun ((x,y),z) ↦ (1+x)*(1+y)*(1+z)+x*y*z)

def Operands.weight (o : Operands) (s : Shape) (channel row : List E) : E :=
  let words := log2Ceil s.tupleWords
  let gamma := sumE (o.gamma.zipIdx.map fun (v,j) ↦ v * eqIndex (row.take words) j)
  let tuple := gamma * eqEval (o.slot.take s.slotBits) ((row.drop words).take s.slotBits) *
    eqIndex (o.slot.drop s.slotBits) 0 * eqIndex (row.drop (words + s.slotBits)) 0
  sumE ((List.range 8).map fun i ↦ o.scales.getD i 0 * eqIndex channel i *
    (if i < 3 then eqEval row o.native else if i < 6 then eqEval row o.boolean else tuple))

def TensorClaim.weight (q : TensorClaim) (s : Shape) (point : List E) : E :=
  let channel := point.take 3
  let row := (point.drop 3).take s.outputBits
  let rest := point.drop (3+s.outputBits)
  q.operands.weight s channel row * eqEval q.source (rest.take (1+s.inputBits)) *
    triple q.gateComponents q.sourceComponents (rest.drop (1+s.inputBits))

/-- The chi-operand output weight on the 25 live lanes. -/
def RoundClaim.outputWeight (q : RoundClaim) (point : List E) : E :=
  let lanes := eqKernel (q.output.drop 6)
  let values := (List.range 25).map fun lane ↦
    let shifted := fun k ↦ lanes.getD (keccakAlong (64*lane) k / 64) 0
    lanes.getD lane 0 + q.beta * (shifted 4 + q.beta * shifted 3)
  eqEval (q.output.take 6) (point.take 6) * dot values ((eqKernel (point.drop 6)).take 25)

def RoundClaim.weight (q : RoundClaim) (point : List E) : E :=
  q.outputWeight (point.take wireBits) * eqEval q.input (point.drop wireBits)

/-- Terminal weights for all children, consuming each child's consecutive scalars. -/
def terminalWeights (s : Shape) (point : List E) :
    List FoldChild → List E → E × E
  | [], _ => (0,0)
  | child :: rest, weights =>
    let w := weights.take child.arity
    let tail := terminalWeights s point rest (weights.drop child.arity)
    let tensor := w.getD 0 0 * eqEval child.inherited.tensor.point (point.take s.tensorBits) +
      w.getD 1 0 * child.fresh.weight s (point.take s.tensorBits)
    let keccak := w.getD 2 0 * eqEval child.inherited.keccakPoint (point.take matrixBits) +
      sumE ((child.keccak.zip (w.drop 3)).map fun (q,v) ↦ v * q.weight (point.take matrixBits))
    (tensor + tail.1, keccak + tail.2)

def terminalValue (s : Shape) (children : List FoldChild) (weights point : List E)
    (tensor keccak : E) : E :=
  let (ht,hk) := terminalWeights s point children weights
  ht * tensor * eqIndex (point.drop s.tensorBits) 0 +
    hk * keccak * eqIndex (point.drop matrixBits) 0

/-- One independent coefficient per incoming claim and one shared quadratic sumcheck. -/
def foldProgram (s : Shape) (children : List FoldChild) : VerifierProgram MatrixPair := do
  VerifierProgram.require (children ≠ [] ∧ ∀ child ∈ children, child.WellFormed s)
  let weights ← VerifierProgram.sampleChallenges (children.foldl (fun n c ↦ n+c.arity) 0)
  let target := dot (children.flatMap FoldChild.values) weights
  let (point, claimed) ← sumcheck target 3 (List.replicate (max s.tensorBits matrixBits) none)
  let tensor ← VerifierProgram.readScalar
  let keccak ← VerifierProgram.readScalar
  VerifierProgram.require (claimed = terminalValue s children weights point tensor keccak)
  return ⟨⟨s.programId, point.take s.tensorBits, tensor⟩, point.take matrixBits, keccak⟩

/-- Raw fold proofs have their own cursor and seed. Acceptance consumes all bytes. -/
def runFoldWith (π : KeccakState → m KeccakState) (s : Shape)
    (children : List FoldChild) (proof : Proof) : m (Option MatrixPair) := do
  if ¬(children ≠ [] ∧ ∀ child ∈ children, child.WellFormed s) then return none
  let digest ← foldDigestWith π s children
  let seed ← π (seedInput s.programId digest)
  let some (pair, state) ← Compile.run π (foldProgram s children) ⟨⟨seed, [], none⟩, proof, [], {}⟩
    | return none
  return if state.proof.isEmpty then some pair else none

end RCSModel.Accumulator
end
