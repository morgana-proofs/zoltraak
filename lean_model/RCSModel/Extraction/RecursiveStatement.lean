module

public import RCSModel.Extraction.Binding

/-! Public input encoding used by `programs::aggregate::{public_input,read_output}`.
Signer rows contain four public-key words followed by four message words.
There are two carried openings, with22 coordinates in the Keccak matrix point. -/

@[expose] public section
namespace RCSModel.Extraction.PermCS

open RCSModel.R1CSKeccakPermCS LeanVM.Parameters LeanVM.Protocol

structure CarriedClaims (dimension : Nat) where
  tensorPoint : Vector F128 dimension
  tensorValue : F128
  keccakPoint : Vector F128 22
  keccakValue : F128

structure RecursiveStatement (dimension : Nat) where
  signers : Array (Vector UInt64 8)
  carried : CarriedClaims dimension

def fieldWords (value : F128) : List UInt64 :=
  [(value.limb 0).lane, (value.limb 1).lane]

def CarriedClaims.fields {d} (claims : CarriedClaims d) : List F128 :=
  claims.tensorPoint.toList ++ [claims.tensorValue] ++ claims.keccakPoint.toList ++ [claims.keccakValue]

def CheckedProgram.nativeId (program : CheckedProgram) : Digest256 :=
  Vector.ofFn fun i => ((program.data.nativeVerifier.programId).getD i.val 0).toUInt64

def RecursiveStatement.publicWords {d} (statement : RecursiveStatement d) (id : Digest256) :
    List UInt64 :=
  [statement.signers.size.toUInt64] ++ id.toList ++ statement.carried.fields.flatMap fieldWords

theorem fieldWords_length (fields : List F128) :
    (fields.flatMap fieldWords).length = 2 * fields.length := by
  induction fields with
  | nil => rfl
  | cons value fields ih =>
    simp only [List.flatMap_cons, List.length_append, fieldWords, List.length_cons, List.length_nil] at *
    omega

theorem RecursiveStatement.publicWords_length {d} (statement : RecursiveStatement d)
    (id : Digest256) : (statement.publicWords id).length = 5 + 2*(d+24) := by
  have length : statement.carried.fields.length = d + 24 := by
    simp [CarriedClaims.fields]
  simp only [publicWords, List.length_append, List.length_cons, List.length_nil,
    Vector.length_toList, fieldWords_length, length]

def busMessage (bus : Nat) (tag key : UInt64) (payload : List UInt64) : Message bus :=
  fun i => ([tag, key] ++ payload).getD i.val 0

def RecursiveStatement.WellFormed {d} (statement : RecursiveStatement d) (bus : Nat) : Prop :=
  statement.signers.size < 2^32 ∧ 2 + (5 + 2*(d+24)) ≤ bus ∧ 10 ≤ bus

/-- The external permutation boundary contains the entry receipt and exactly
one read-once-memory message per signer. Recursive executions use empty RAM. -/
def RecursiveStatement.boundary {d} (statement : RecursiveStatement d) (bus : Nat)
    (entry : UInt64) (id : Digest256) : RCSModel.AbstractPermCS.Statement (Message bus) where
  publicSend := Multiset.ofList (
    busMessage bus 0 entry (statement.publicWords id) ::
    (statement.signers.toList.zipIdx.map fun (row, index) =>
      busMessage bus 2 index.toUInt64 row.toList))
  publicReceive := 0

def BoundProgram.recursiveBoundary {text pinned} (program : BoundProgram text pinned)
    (statement : RecursiveStatement program.parsed.data.nativeVerifier.tensorDimension) :
    RCSModel.R1CSKeccakPermCS.Statement program.parsed.data.config :=
  statement.boundary program.parsed.data.config.bus_words program.parsed.data.entry.toUInt64
    program.parsed.nativeId

/-- Concrete acceptance of the byte-bound program supplies a balanced abstract
trace with the exact encoded carried claims and address-indexed signer rows. -/
theorem BoundProgram.recursive_accepts_toAbstract {text pinned}
    (program : BoundProgram text pinned)
    (statement : RecursiveStatement program.parsed.data.nativeVerifier.tensorDimension)
    (accepted : program.program.Accepts (program.recursiveBoundary statement)) :
    RCSModel.AbstractPermCS.Accepts program.program.toAbstract (program.recursiveBoundary statement) :=
  program.accepts_toAbstract _ accepted

end RCSModel.Extraction.PermCS
