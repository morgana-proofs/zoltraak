module

public import RCSModel.Accumulator.InputRelabel

/-! Exact transcript transport outside zero-capacity permutation answers.
The predicate concerns outputs of the partial answer table, and deliberately
places no restriction on the deterministic initial seeding input. -/
@[expose] public section
namespace RCSModel.Accumulator.SeedPermutation

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom OracleComp

/-- All exposed permutation answers have nonzero capacity. This is obtained
from a no-bad final log, rather than asserted for a total permutation. -/
def NonzeroAnswers (F : KeccakState → Option KeccakState) : Prop :=
  ∀ input output, F input = some output → capOf output ≠ 0

theorem duplex_transport (F : KeccakState → Option KeccakState) (sponge : Sponge)
    (good : capOf sponge.state ≠ 0) :
    duplex (fun state => F (input state)) sponge = duplex F sponge := by
  simp only [duplex,input_duplex sponge good]

theorem duplex_safe (F : KeccakState → Option KeccakState) (safe : NonzeroAnswers F)
    (sponge result : Sponge) (run : duplex F sponge = some result) : capOf result.state ≠ 0 := by
  unfold duplex at run
  simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
  obtain ⟨output,answer,rfl⟩ := run
  exact safe _ _ answer

theorem absorb_transport (F : KeccakState → Option KeccakState) (sponge : Sponge) (x : E) (tag : Nat)
    (good : capOf sponge.state ≠ 0) :
    Compile.absorb (fun state => F (input state)) sponge x tag = Compile.absorb F sponge x tag := by
  simp only [Compile.absorb]
  split
  · rw [duplex_transport F sponge good]
  · rfl

theorem absorb_safe (F : KeccakState → Option KeccakState) (safe : NonzeroAnswers F)
    (sponge result : Sponge) (x : E) (tag : Nat) (good : capOf sponge.state ≠ 0)
    (run : Compile.absorb F sponge x tag = some result) : capOf result.state ≠ 0 := by
  unfold Compile.absorb at run
  split at run
  · simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
    obtain ⟨next,step,rfl⟩ := run
    exact duplex_safe F safe sponge next step
  · simp only [pure,bind,Option.bind_some,Option.some.injEq] at run
    subst result
    exact good

theorem squeeze_transport (F : KeccakState → Option KeccakState) (sponge : Sponge)
    (good : capOf sponge.state ≠ 0) :
    squeeze (fun state => F (input state)) sponge = squeeze F sponge := by
  simp only [squeeze]
  split
  · rfl
  · rw [duplex_transport F sponge good]

theorem squeeze_safe (F : KeccakState → Option KeccakState) (safe : NonzeroAnswers F)
    (sponge : Sponge) (result : E × Sponge) (good : capOf sponge.state ≠ 0)
    (run : squeeze F sponge = some result) : capOf result.2.state ≠ 0 := by
  unfold squeeze at run
  split at run
  · simp only [pure,Option.some.injEq] at run
    subst result
    exact good
  · simp only [bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
    obtain ⟨next,step,rfl⟩ := run
    exact duplex_safe F safe sponge next step

/-- Every scalar read/sample in the actual accumulator follows the same native
execution after the seed. There are no hidden hash queries or grind steps. -/
theorem run_transport (H : Bytes → Option Digest256) (F : KeccakState → Option KeccakState)
    (safe : NonzeroAnswers F) {α : Type} (program : VerifierProgram α) (only : RomSpec.ScalarOnly program)
    (state : VerifierProgramState) (good : capOf state.sponge.state ≠ 0) :
    runWithHash H (fun state => F (input state)) program state = runWithHash H F program state := by
  induction only generalizing state with
  | ret a => rfl
  | fail => rfl
  | read k all ih =>
    simp only [runWithHash]
    split
    · rename_i x rest scalar ground
      rw [absorb_transport F state.sponge x dsObserve good]
      cases step : Compile.absorb F state.sponge x dsObserve with
      | none => rfl
      | some next =>
        simp only [bind,Option.bind_some]
        exact ih x _ (absorb_safe F safe state.sponge next x dsObserve good step)
    · rfl
  | sample k all ih =>
    simp only [runWithHash]
    rw [squeeze_transport F state.sponge good]
    cases step : squeeze F state.sponge with
    | none => rfl
    | some result =>
      simp only [bind,Option.bind_some]
      exact ih result.1 _ (squeeze_safe F safe state.sponge result good step)

/-- Native proof parsing, including exact EOF, is preserved by the transport. -/
theorem proof_transport (H : Bytes → Option Digest256) (F : KeccakState → Option KeccakState)
    (safe : NonzeroAnswers F) (program : VerifierProgram Bool) (only : RomSpec.ScalarOnly program)
    (seed : KeccakState) (good : capOf seed ≠ 0) (proof : Proof) :
    runProofWithHash H (fun state => F (input state)) program seed proof =
      runProofWithHash H F program seed proof := by
  unfold runProofWithHash
  rw [run_transport H F safe program only _ good]

/-- The initial input is allowed to have zero capacity; only its returned
answer must satisfy the final-log invariant. -/
theorem native_seed_safe (H : Bytes → Option Digest256) (F : KeccakState → Option KeccakState)
    (safe : NonzeroAnswers F) (s : Shape) (children : List FoldChild) (seed : KeccakState)
    (run : (FoldSeed.native s children).run H F = some seed) : capOf seed ≠ 0 := by
  unfold Seed.run at run
  simp only [bind,Option.bind_eq_some_iff] at run
  obtain ⟨answers,_,answer⟩ := run
  exact safe _ _ answer

/-- Exact native versus compiler seed/body agreement under a partial answer
log with no zero-capacity F answer. All child record bytes remain native. -/
theorem verify_transport (H : Bytes → Option Digest256) (F : KeccakState → Option KeccakState)
    (safe : NonzeroAnswers F) (s : Shape) (children : List FoldChild)
    (program : VerifierProgram Bool) (only : RomSpec.ScalarOnly program) (proof : Proof) :
    verify H (fun state => F (input state)) (FoldSeed.relabeled s children) program proof =
      verify H F (FoldSeed.native s children) program proof := by
  unfold verify
  rw [FoldSeed.relabeled_run]
  cases step : (FoldSeed.native s children).run H F with
  | none => rfl
  | some seed =>
    simp only [bind,Option.bind_some]
    exact proof_transport H F safe program only seed (native_seed_safe H F safe s children seed step) proof

theorem NonzeroAnswers.relabel {F : KeccakState → Option KeccakState} (safe : NonzeroAnswers F) :
    NonzeroAnswers (fun state => F (input state)) := fun _state output answer => safe _ output answer

theorem verify_transport_native (H : Bytes → Option Digest256) (F : KeccakState → Option KeccakState)
    (safe : NonzeroAnswers F) (s : Shape) (children : List FoldChild)
    (program : VerifierProgram Bool) (only : RomSpec.ScalarOnly program) (proof : Proof) :
    verify H (fun state => F (input state)) (FoldSeed.native s children) program proof =
      verify H F (FoldSeed.relabeled s children) program proof := by
  have same : (fun state => F (input (input state))) = F := funext fun state => by rw [input_involutive]
  have result := verify_transport H (fun state => F (input state)) safe.relabel s children program only proof
  rw [same] at result
  exact result.symm

/-- The pinned compiler's failure event already covers every zero-capacity
answer. No additional seeding/collision assumption is required. -/
theorem nonzero_of_noFail {X : Type} (seeds : Seeds X) (log : Log) (good : ¬ Fail seeds log) :
    NonzeroAnswers (lookF log) := by
  intro query output answer zero
  obtain ⟨i,hi,entry,_⟩ := (lookF_eq_some_iff log query output).mp answer
  apply good
  refine ⟨i,hi,?_⟩
  rw [entry]
  exact Or.inr (Or.inr zero)

end RCSModel.Accumulator.SeedPermutation
end
