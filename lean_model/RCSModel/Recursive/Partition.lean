module

public import RCSModel.XMSS.Specification
public import RCSModel.Standalone.Execution
public import RCSModel.Extraction.RecursiveStatement

/-! Application semantics of one recursive node. A segment carries the original public rows,
including duplicate signers. Internal children open one proof per proper segment, and the parent
runs one accumulator on their ordered list. -/

@[expose] public section

namespace RCSModel.Recursive

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open RCSModel.Extraction.PermCS (CarriedClaims RecursiveStatement)
open RCSModel.Accumulator (MatrixPair FoldChild)

abbrev Row := Vector UInt64 8

def Row.claim (row : Row) : XMSS.Claim :=
  let bytes := row.toList.flatMap KeccakHash.wordBytes
  ⟨⟨Vector.ofFn fun i ↦ bytes.getD i.val 0⟩,⟨Vector.ofFn fun i ↦ bytes.getD (32+i.val) 0⟩⟩

def Signed (row : Row) : Prop :=
  ∃ sig, XMSS.Accepts row.claim.publicKey row.claim.message sig

/-- The single/child/done cursor, read in increasing address order. The child branch also
requires a row outside its range, the strict measure used by recursive verification. -/
inductive Partition (size : Nat) : List Row → List (List Row) → Prop where
  | done : Partition size [] []
  | single {tail parts} (row : Row) (rest : Partition size tail parts) :
      Partition size (row :: tail) ([row] :: parts)
  | child {tail parts chunk} (two : 2 ≤ chunk.length) (proper : chunk.length < size)
      (rest : Partition size tail parts) : Partition size (chunk ++ tail) (chunk :: parts)

theorem Partition.flatten {n rows parts} (p : Partition n rows parts) : parts.flatten = rows := by
  induction p with
  | done => rfl
  | single _ _ ih => simp [ih]
  | child _ _ _ ih => simp [ih]

theorem Partition.child_smaller {n rows parts chunk} (p : Partition n rows parts)
    (member : chunk ∈ parts) (two : 2 ≤ chunk.length) : chunk.length < n := by
  induction p with
  | done => simp at member
  | single row _ ih =>
    rcases List.mem_cons.mp member with rfl | h
    · simp at two
    · exact ih h
  | child _ proper _ ih =>
    rcases List.mem_cons.mp member with rfl | h
    · exact proper
    · exact ih h

theorem Partition.check_parts_iff {n rows parts} (p : Partition n rows parts) (P : Row → Prop) :
    (∀ part ∈ parts, ∀ row ∈ part, P row) ↔ ∀ row ∈ rows, P row := by
  rw [← p.flatten]
  constructor
  · intro h row hr
    obtain ⟨part,hp,hm⟩ := List.mem_flatten.mp hr
    exact h part hp row hm
  · intro h part hp row hr
    exact h row (List.mem_flatten.mpr ⟨part,hp,hr⟩)

/-- Honest direct leaves can always partition a bounded list as singletons. -/
theorem singletons (n : Nat) (rows : List Row) : Partition n rows (rows.map (fun r ↦ [r])) := by
  induction rows with
  | nil => exact .done
  | cons r _ ih => exact .single r ih

def carried {d} (id : Digest256) (c : CarriedClaims d) : MatrixPair :=
  ⟨⟨id,c.tensorPoint.toList,c.tensorValue⟩,c.keccakPoint.toList,c.keccakValue⟩

/-- Direct leaves expose canonical zero evaluations at unused tensor source 3 and Keccak row 1600. -/
def neutral (k : Standalone.Key) : MatrixPair :=
  let pre := 3+k.outputBits
  let pt := List.replicate pre 0 ++ [1,1] ++ List.replicate (k.toShape.tensorBits-pre-2) 0
  ⟨⟨k.programId,pt,0⟩,selectorPoint 1600 11 ++ List.replicate 11 0,0⟩

def Decides (k : Standalone.Key) (p : MatrixPair) : Prop :=
  p.tensor.programId = k.programId ∧ p.tensor.point.length = k.toShape.tensorBits ∧
  p.keccakPoint.length = 22 ∧ p.tensor.value = k.matrix p.tensor.point ∧
  p.keccakValue = Standalone.roundMatrix p.keccakPoint

structure Child (k : Standalone.Key) where
  publicData : RecursiveStatement k.toShape.tensorBits
  header : Standalone.Header
  counts : List UInt32
  logInvRate : UInt32
  proof : Proof
  advice : List E

def Child.statement {k} (c : Child k) : Standalone.Statement :=
  ⟨c.counts,c.publicData.publicWords k.programId,[],[],
    c.publicData.signers.toList.map Vector.toList,c.logInvRate⟩

def Child.openWith {k} {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (c : Child k) :
    m (Option FoldChild) := do
  if c.logInvRate != 1 && c.logInvRate != 2 then return none
  let some o ← Standalone.deferWith π ⟨k,c.statement,c.header⟩ c.proof c.advice | return none
  return some ⟨carried k.programId c.publicData.carried, o.tensor, o.keccak⟩

def Child.openProof {k} (c : Child k) : Option FoldChild := c.openWith (m := Id) keccakF1600

/-- Direct signatures and deferred children in traversal order. Singleton signature bytes are private. -/
inductive Segment (k : Standalone.Key) : List Row → List FoldChild → Prop where
  | leaf (row : Row) (h : Signed row) : Segment k [row] []
  | child (c : Child k) (o : FoldChild) (two : 2 ≤ c.publicData.signers.size)
      (opened : c.openProof = some o) : Segment k c.publicData.signers.toList [o]

inductive Segments (k : Standalone.Key) : List (List Row) → List FoldChild → Prop where
  | nil : Segments k [] []
  | cons {rows parts child rest} (h : Segment k rows child) (t : Segments k parts rest) :
      Segments k (rows :: parts) (child ++ rest)

/-- Exactly one fold covers all child obligations. A node without children exposes the neutral pair. -/
inductive Finish (k : Standalone.Key) : List FoldChild → MatrixPair → Prop where
  | leaf : Finish k [] (neutral k)
  | fold {first rest output} (proof : Proof)
      (opened : Accumulator.runFoldWith (m := Id) keccakF1600 k.toShape (first :: rest) proof = some output) :
      Finish k (first :: rest) output

def Node (k : Standalone.Key) (rows : List Row) (out : MatrixPair) : Prop :=
  ∃ parts children, Partition rows.length rows parts ∧ Segments k parts children ∧ Finish k children out

/-- The all-singletons execution witnesses the high-level recursion relation for any signed input. -/
theorem direct_node (k : Standalone.Key) (rows : List Row) (h : ∀ r ∈ rows, Signed r) :
    Node k rows (neutral k) := by
  refine ⟨_,[],singletons rows.length rows,?_,.leaf⟩
  induction rows with
  | nil => exact .nil
  | cons r rs ih =>
    exact Segments.cons (.leaf r (h r (by simp))) (ih fun a ha ↦ h a (by simp [ha]))

end RCSModel.Recursive
