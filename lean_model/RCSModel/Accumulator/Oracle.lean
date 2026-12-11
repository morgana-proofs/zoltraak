module

public import RCSModel.Accumulator.Concrete
public import RCSModel.Soundness.OracleExecution
import LeanVM.Protocol.WithHashBridge

/-! Exact accumulator oracle experiment. Record hashing, transcript seeding and
proof verification all share the adversary's underlying permutation oracle. -/
@[expose] public section
namespace RCSModel.Accumulator.Oracle

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash OracleComp
open TensorSemantics

def hashWordsUsing {m : Type → Type} [Monad m] (hash : Bytes → m Digest256)
    (words : List UInt64) : m Digest256 := hash (words.flatMap wordBytes)

def recordDigestUsing {m : Type → Type} [Monad m] (hash : Bytes → m Digest256)
    (kind : Nat) (data : List E) : m Digest256 :=
  hashWordsUsing hash ([foldRecord,kind.toUInt64,data.length.toUInt64] ++
    data.flatMap fun x ↦ [(x.limb 0).lane,(x.limb 1).lane])

def foldDigestUsing {m : Type → Type} [Monad m] (hash : Bytes → m Digest256)
    (s : Shape) (children : List FoldChild) : m Digest256 := do
  let seed ← hashWordsUsing hash ([foldSeed]++s.programId.toList++[children.length.toUInt64])
  children.foldlM (fun digest child ↦ child.records.foldlM (fun digest record ↦ do
    let encoded ← recordDigestUsing hash record.1 record.2
    hashWordsUsing hash ([foldLink]++digest.toList++encoded.toList)) digest) seed

theorem foldDigestUsing_native {m : Type → Type} [Monad m]
    (π : KeccakState → m KeccakState) (s : Shape) (children : List FoldChild) :
    foldDigestUsing (keccak256With π) s children = foldDigestWith π s children := rfl

private theorem simulate_foldlM {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl Rom.KeccakCalls m) {α β : Type} (list : List α)
    (f : β → α → OracleComp Rom.KeccakCalls β) (initial : β) :
    simulateQ impl (list.foldlM f initial) =
      list.foldlM (fun acc x ↦ simulateQ impl (f acc x)) initial := by
  induction list generalizing initial with
  | nil => simp
  | cons x xs ih => simp only [List.foldlM_cons,simulateQ_bind,ih]

theorem simulate_foldDigestUsing {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl Rom.KeccakCalls m) (s : Shape) (children : List FoldChild) :
    simulateQ impl (foldDigestUsing Rom.callKeccak256 s children) =
      foldDigestUsing (Rom.implH impl) s children := by
  simp only [foldDigestUsing,simulateQ_bind,hashWordsUsing,Rom.simulateQ_queryH]
  apply congrArg (fun continuation ↦ _ >>= continuation)
  funext digest
  rw [simulate_foldlM]
  apply congrArg (fun f ↦ children.foldlM f digest)
  funext acc child
  rw [simulate_foldlM]
  apply congrArg (fun f ↦ child.records.foldlM f acc)
  funext d record
  simp only [recordDigestUsing,hashWordsUsing,simulateQ_bind,Rom.simulateQ_queryH]

/-- The pinned ROM compiler's simulation theorem generalized from Bool to a
returned matrix pair. The operational interpreter itself is unchanged. -/
theorem simulate_run {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl Rom.KeccakCalls m) {α : Type} :
    ∀ (program : VerifierProgram α) (state : VerifierProgramState),
      simulateQ impl (runWithHash Rom.callKeccak256 Rom.callKeccakF1600 program state) =
        runWithHash (Rom.implH impl) (Rom.implF impl) program state
  | .ret _, _ => by simp [runWithHash]
  | .fail, _ => by simp [runWithHash]
  | .read k, state => by
    simp only [runWithHash]
    split
    · simp only [simulateQ_bind,Rom.simulateQ_absorb]
      apply congrArg (fun continuation ↦ _ >>= continuation)
      funext sponge
      exact simulate_run impl _ _
    · simp
  | .sample k, state => by
    simp only [runWithHash,simulateQ_bind,Rom.simulateQ_squeeze]
    apply congrArg (fun continuation ↦ _ >>= continuation)
    funext result
    exact simulate_run impl _ _
  | .grind _ _, _ => by
    simp only [runWithHash]
    split
    · simp only [simulateQ_bind,Rom.simulateQ_absorbNonce]
      apply congrArg (fun continuation ↦ _ >>= continuation)
      funext result
      split
      · exact simulate_run impl _ _
      · simp
    · simp
  | .commit _ _ _ _, _ => by
    simp only [runWithHash]
    split
    · split
      · simp only [simulateQ_bind,Rom.simulateQ_absorb]
        apply congrArg (fun continuation ↦ _ >>= continuation)
        funext first
        apply congrArg (fun continuation ↦ _ >>= continuation)
        funext second
        exact simulate_run impl _ _
      · simp
    · simp
  | .query _ _ _, _ => by
    simp only [runWithHash]
    split
    · simp only [simulateQ_bind,Rom.simulateQ_open]
      apply congrArg (fun continuation ↦ _ >>= continuation)
      funext result
      split
      · exact simulate_run impl _ _
      · simp
    · simp

def foldQueries (s : Shape) (children : List FoldChild) (proof : Proof) :
    OracleComp Rom.KeccakCalls (Option MatrixPair) := do
  if ¬(children ≠ [] ∧ ∀ child ∈ children, child.WellFormed s) then return none
  let digest ← foldDigestUsing Rom.callKeccak256 s children
  let seed ← Rom.callKeccakF1600 (seedInput s.programId digest)
  let some (pair,state) ← runWithHash Rom.callKeccak256 Rom.callKeccakF1600 (foldProgram s children)
    ⟨⟨seed,[],none⟩,proof,[],{}⟩ | return none
  return if state.proof.isEmpty then some pair else none

theorem simulate_foldQueries {m : Type → Type} [Monad m] [LawfulMonad m]
    (π : KeccakState → m KeccakState) (s : Shape) (children : List FoldChild) (proof : Proof) :
    simulateQ (RCSModel.Soundness.sharedOracle π) (foldQueries s children proof) =
      runFoldWith π s children proof := by
  unfold foldQueries runFoldWith
  split
  · simp
  · simp only [simulateQ_bind,simulate_foldDigestUsing]
    rw [show Rom.implH (RCSModel.Soundness.sharedOracle π) = keccak256With π from rfl,
      foldDigestUsing_native]
    apply congrArg (fun continuation ↦ _ >>= continuation)
    funext digest
    simp only [Rom.simulateQ_queryF]
    apply congrArg (fun continuation ↦ _ >>= continuation)
    funext seed
    simp only [simulate_run]
    rw [show Rom.implF (RCSModel.Soundness.sharedOracle π) = π from rfl,
      show Rom.implH (RCSModel.Soundness.sharedOracle π) = keccak256With π from rfl,
      ← run_eq_withHash]
    apply congrArg (fun continuation ↦ _ >>= continuation)
    funext result
    split <;> simp

structure Attempt where
  children : List FoldChild
  proof : Proof

def PairValid (key : Standalone.Key) (pair : MatrixPair) : Prop :=
  pair.tensor.value = key.matrix pair.tensor.point ∧
    pair.keccakValue = Standalone.roundMatrix pair.keccakPoint

noncomputable def game (key : Standalone.Key)
    (adversary : OracleComp Common.RandomPermutationOracles Attempt) :
    OracleComp Common.RandomPermutationOracles Bool := by
  classical
  exact do
    let attempt ← adversary
    let result ← runFoldWith Common.queryPermutation key.toShape attempt.children attempt.proof
    return match result with
    | none => false
    | some pair => decide (PairValid key pair ∧
        ∃ i, inputErrors key.toShape (programEntries key) RCSModel.Soundness.KeccakMatrix.entries attempt.children i ≠ 0)

/-- Exact shared-permutation acceptance experiment: the prover may make oracle
queries before choosing every child record and the proof. No independent hash
oracle or freely chosen transcript challenges are substituted in this equality. -/
theorem game_eq_queries (key : Standalone.Key)
    (adversary : OracleComp Common.RandomPermutationOracles Attempt) :
    game key adversary = (by
      classical
      exact do
        let attempt ← adversary
        let result ← simulateQ (RCSModel.Soundness.sharedOracle Common.queryPermutation)
          (foldQueries key.toShape attempt.children attempt.proof)
        return match result with
        | none => false
        | some pair => decide (PairValid key pair ∧
          ∃ i, inputErrors key.toShape (programEntries key) RCSModel.Soundness.KeccakMatrix.entries attempt.children i ≠ 0)) := by
  simp only [game,simulate_foldQueries]

end RCSModel.Accumulator.Oracle
end
