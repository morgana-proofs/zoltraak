module

public import RCSModel.Soundness.Game
public import LeanVM.Protocol.Compile.Rom.Bridge
import LeanVM.Protocol.WithHashBridge

/-! Exact specialization of the pinned hash/permutation oracle compiler to
the standalone verifier's public input hash, seeding, and proof parser. -/

@[expose] public section
namespace RCSModel.Soundness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open OracleComp

/-- The header is chosen before its digest enters the transcript. -/
def layoutSeed (s : Standalone.Layout) : Rom.Seed :=
  ⟨[fun _ ↦ s.bytes], fun ds ↦ seedInput s.key.programId (ds.getD 0 default)⟩

/-- The RCS identifier occupies lanes 0–3 and the public digest occupies lanes
4–7. Reading the latter four lanes recovers the compiler's statement index. -/
theorem seedInput_injective_digest (iv : Digest256) : Function.Injective (seedInput iv) := by
  intro a b h
  apply Vector.ext
  intro i hi
  have lane := congrArg (fun (v : KeccakState) ↦ v[i+4]'(by omega)) h
  simpa [seedInput, show ¬ i+4 < 4 by omega, show i+4 < 8 by omega] using lane

/-- Public-data hashing occurs before entering the pinned ROM compiler. Its
statement type is the resulting digest. The key remains fixed across all these digests. -/
def digestSeeds (iv : Digest256) : Rom.Seeds Digest256 where
  seed := fun d ↦ ⟨[], fun _ ↦ seedInput iv d⟩
  root := fun _ ↦ []
  offs := []
  refs := by
    intro x ds length i hi
    change ds.length = 0 at length
    omega
  cap0 := fun d _ ↦ Rom.capOf_seedInput iv d
  inj := by
    intro H inj a b ds ds' ha hb eq
    exact seedInput_injective_digest iv eq

def verifierQueries (s : Standalone.Layout) (proof : Proof) : OracleComp Rom.KeccakCalls Bool :=
  match proof.getLast? with
  | none => pure false
  | some lanes => Rom.verifierComp (layoutSeed s)
      ((Standalone.verifyProgram s lanes.toNat).bind fun _ ↦ .ret true) proof.dropLast

theorem verifierQueries_digest (s : Standalone.Layout) (proof : Proof) (lanes : UInt8)
    (h : proof.getLast? = some lanes) :
    verifierQueries s proof = (do
      let d ← Rom.callKeccak256 s.bytes
      Rom.verifierComp ((digestSeeds s.key.programId).seed d)
        ((Standalone.verifyProgram s lanes.toNat).bind fun _ ↦ .ret true) proof.dropLast) := by
  simp [verifierQueries,h,Rom.verifierComp,Rom.verify,layoutSeed,digestSeeds,Rom.Seed.run,Rom.Seed.hsRun]

/-- Both kinds of query use the same underlying permutation. This works in a
stateful oracle monad and preserves every query, including Merkle authentication. -/
def sharedOracle {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) :
    QueryImpl Rom.KeccakCalls m
  | .inl bytes => KeccakHash.keccak256With π bytes
  | .inr state => π state

theorem simulate_verifier {m : Type → Type} [Monad m] [LawfulMonad m]
    (π : KeccakState → m KeccakState) (s : Standalone.Layout) (proof : Proof) :
    simulateQ (sharedOracle π) (verifierQueries s proof) = Standalone.verifyWith π s proof := by
  cases h : proof.getLast? with
  | none => simp [verifierQueries,Standalone.verifyWith,h]
  | some lanes =>
    simp only [verifierQueries,h,Rom.simulateQ_verify,Standalone.verifyWith,Rom.verify,
      layoutSeed,Rom.Seed.run,Rom.Seed.hsRun,Rom.implH,Rom.implF,sharedOracle,
      List.nil_append,List.getD_cons_zero,pure_bind,bind_assoc,runProof_eq_withHash]
    rfl

/-- The oracle adversary may choose both header and proof after interacting with
the common permutation. Replacing the verifier in its game preserves the experiment. -/
theorem executionGame_eq_queries {cfg : R1CSKeccakPermCS.ProgramConfig}
    (p : R1CSKeccakPermCS.Program cfg) (k : Standalone.Key)
    (adv : OracleComp Common.RandomPermutationOracles Attempt) :
    executionGame p k adv = (by
      classical
      exact do
        let a ← adv
        let accept ← simulateQ (sharedOracle Common.queryPermutation)
          (verifierQueries ⟨k,a.statement,a.header⟩ a.proof)
        return accept && decide (¬TraceFor p k.entry a.statement a.header)) := by
  simp only [executionGame, simulate_verifier]

end RCSModel.Soundness
