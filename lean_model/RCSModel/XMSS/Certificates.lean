module

public import RCSModel.XMSS.WotsDirectPorts
public import RCSModel.XMSS.PathStep
public import RCSModel.XMSS.BatchController
public import RCSModel.XMSS.LoopAdditions
public import RCSModel.XMSS.BatchEntry
public import RCSModel.XMSS.Dispatch
public import RCSModel.XMSS.Chains
public import RCSModel.XMSS.WotsEntry
public import RCSModel.XMSS.WotsTerminal
public import RCSModel.XMSS.Sponges
public import RCSModel.XMSS.Formatters

/-! Proof-carrying identification of the production components covered so far. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

/--
Descriptor identities for seventeen of the twenty components. This certificate
alone does not assert XMSS correctness. Batch and path local word rules are
proved separately; the complete WOTS rule and global tagged-bus composition
remain separate obligations.
-/
structure CertifiedSubset (program : CheckedProgram) : Type where
  lookups : CertifiedWotsLookups program
  routing : WotsRouting lookups
  direct : WotsDirectPorts lookups
  path : CertifiedPathStep program
  controller : CertifiedBatchController program
  additions : CertifiedLoopAdditions program
  entry : CertifiedBatchEntry program
  controls : CertifiedControls program
  dispatch : CertifiedDispatch program
  chains : CertifiedChains program
  wotsEntry : CertifiedWotsEntry program
  wotsTerminal : CertifiedWotsTerminal program
  sponges : CertifiedSponges program
  formatters : CertifiedFormatters program

def certifySubset (program : CheckedProgram) : Except String (CertifiedSubset program) := do
  let lookups ← certifyWotsLookups program
  return ⟨lookups, ← checkWotsRouting lookups, ← checkWotsDirectPorts lookups, ← certifyPathStep program, ← certifyBatchController program, ← certifyLoopAdditions program, ← certifyBatchEntry program, ← certifyControls program, ← certifyDispatch program, ← certifyChains program,
    ← certifyWotsEntry program, ← certifyWotsTerminal program, ← certifySponges program,
    ← certifyFormatters program⟩

/--
A checked raw descriptor identity rewrites the actual extracted program's local
abstract relation to the component whose arbitrary-frame lemmas were proved.
-/
theorem abstract_component_eq (program : CheckedProgram)
    (i : Fin program.toConcrete.n_components) (expected : R1cs)
    (identity : program.data.components[i.val]? = some (.r1cs expected)) :
    program.toConcrete.toAbstract i =
      (expected.toConcrete program.data.config.bus_words).toAbstract := by
  unfold Program.toAbstract
  rw [program.component_eq i expected identity]

end RCSModel.XMSS.Production
