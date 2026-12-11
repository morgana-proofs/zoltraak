module

public import RCSModel.Accumulator.Duplex
public import LeanVM.Protocol.Rpm.Generic

/-! Instantiation of the pinned ROM-to-shared-permutation transfer. The
adversary keeps external forward/inverse access to the same permutation used
by all record hashes and transcript calls. Coin queries are allowed and free
in its query budget. Honest hashing costs one call per padded sponge block. -/
@[expose] public section
namespace RCSModel.Accumulator.NativeRom

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.Rom LeanVM.Protocol.KeccakGkr LeanVM.Rpm OracleComp OracleSpec
open PublicPrefix TensorSemantics
open scoped ENNReal

/-- Shared random-permutation soundness against a forward/inverse-query
adversary. `QV` counts verifier H/F queries; `QP` counts its actual underlying
permutation calls, including every padded header/record/link hash block. -/
theorem deterministic_shared_permutation_soundness (s : Shape) (tensor keccak : List SparseEntry)
    (adversary : OracleComp (Common.permutationOracleSpec KeccakState) (Children s × Proof))
    (QA : Nat) (hA : IsTotalQueryBound adversary QA) (QV QP : Nat)
    (hV : ∀ z, IsTotalQueryBound (verifier s tensor keccak z) QV)
    (hP : ∀ z, Common.QueryCostAtMost (verifier s tensor keccak z) hashBlocks QP) :
    Pr{let result ← detRun adversary (verifier s tensor keccak)}[
      result.2 = true ∧ Wrong s tensor keccak result.1.1.val] ≤
      (QA+QV : Nat)*(errE 2+failBound (FoldSeed.seeds s) (QA+QV)) + rpmError (QA+QP) := by
  obtain ⟨ideal,bounded,transfer⟩ := detRun_le_rom adversary (verifier s tensor keccak)
    (native_verifier_duplex s tensor keccak) hA hP
    (fun result => result.2 = true ∧ Wrong s tensor keccak result.1.1.val)
  rw [romStep_eq,prEvent_map] at transfer
  exact transfer.trans (add_le_add (native_adaptive_rom_soundness s tensor keccak ideal QA bounded QV hV) le_rfl)

/-- The final experiment retains one shared external permutation throughout
adversary, record hashing and transcript execution. It also allows private
coins and external inverse-permutation queries. -/
theorem shared_permutation_soundness (s : Shape) (tensor keccak : List SparseEntry)
    (adversary : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) (Children s × Proof))
    (QA : Nat) (hA : Common.QueryCostAtMost adversary Common.permutationCallCost QA) (QV QP : Nat)
    (hV : ∀ z, IsTotalQueryBound (verifier s tensor keccak z) QV)
    (hP : ∀ z, Common.QueryCostAtMost (verifier s tensor keccak z) hashBlocks QP) :
    Pr{let result ← LeanVM.Rpm.runAdversaryThen adversary (verifier s tensor keccak)}[
      result.1.2 = true ∧ Wrong s tensor keccak result.1.1.1.val] ≤
      (QA+QV : Nat)*(errE 2+failBound (FoldSeed.seeds s) (QA+QV)) + rpmError (QA+QP) := by
  obtain ⟨deterministic,bounded,transfer⟩ := rpmRun_le_det hA (verifier s tensor keccak)
    (fun result => result.2 = true ∧ Wrong s tensor keccak result.1.1.val)
  exact transfer.trans (deterministic_shared_permutation_soundness s tensor keccak deterministic QA bounded QV QP hV hP)

end RCSModel.Accumulator.NativeRom
end
