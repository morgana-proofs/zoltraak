module

public import RCSModel.Accumulator.UniversalCertificate

/-! The fixed-program ROM compiler now supports adaptive accumulator child
selection. A seed family must bind its statement to the canonical public root;
the actual chained-hash seed construction is a separate serialization layer. -/
@[expose] public section
namespace RCSModel.Accumulator.PublicPrefix

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Rom LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.KeccakGkr TensorSemantics RomSpec OracleComp
open scoped ENNReal

def Children (s : Shape) := { children : List FoldChild //
  children.length < UInt64.size ∧ ∀ child ∈ children, child.WellFormed s }

theorem universal_doomed (s : Shape) (tensor keccak : List SparseEntry)
    (seeds : Seeds (Children s)) (roots : ∀ children, seeds.root children = root s children.val)
    (z : Children s × Proof) (cache : KeccakCalls.QueryCache)
    (accepted : verify (fun x ↦ cache (.inl x)) (fun x ↦ cache (.inr x)) (seeds.seed z.1)
      (nodeAt (program s tensor keccak) (seeds.root z.1)) z.2 = some true)
    (wrong : Wrong s tensor keccak z.1.val) :
    Doomed (universalCertificate s tensor keccak) seeds z cache := by
  obtain ⟨seed,state,_,executed⟩ := xrun_of_verify_from (seeds.root z.1) accepted
  refine ⟨seeds.root z.1,xrun_prefix _ _ _ _ _ executed,le_rfl,?_,?_⟩
  · rw [roots]
    exact boundary_reads _
  · rw [roots]
    exact universalCertificate_root s tensor keccak z.1.val z.1.property.1 z.1.property.2 wrong

/-- Adaptive selection of the entire child list is covered by one universal
program and one proved certificate. This theorem assumes only the pinned
seed-family interface and its public-root identity, not a soundness certificate
or any multilinearity/evaluation hypothesis. -/
theorem adaptive_records_rom_soundness (s : Shape) (tensor keccak : List SparseEntry)
    (seeds : Seeds (Children s)) (roots : ∀ children, seeds.root children = root s children.val)
    (adversary : OracleComp KeccakCalls (Children s × Proof)) (QA : Nat) (hA : IsTotalQueryBound adversary QA)
    (QV : Nat) (hV : ∀ z, IsTotalQueryBound (verifierFam seeds (program s tensor keccak) z) QV) :
    Pr{let result ← (romExperiment adversary (verifierFam seeds (program s tensor keccak)))}[
      result.1.2 = true ∧ Wrong s tensor keccak result.1.1.1.val] ≤
        (QA+QV : Nat)*(errE 2+failBound seeds (QA+QV)) := by
  have rootValid : ∀ children, RootOk (program s tensor keccak) (seeds.root children) := by
    intro children
    rw [roots]
    exact root_ok s tensor keccak children.val children.property.1 children.property.2
  exact romSound_of_imp (program s tensor keccak) (universalCertificate s tensor keccak) seeds rootValid
    (scalar_universal s tensor keccak).rowsFit (errE 2) (universalCertificate_error s tensor keccak)
    adversary QA hA QV hV (fun z _ ↦ Wrong s tensor keccak z.1.val)
    (fun z cache accepted wrong ↦ universal_doomed s tensor keccak seeds roots z cache accepted wrong)

end RCSModel.Accumulator.PublicPrefix
end
