module

public import RCSModel.XMSS.HonestPathRows

/-! Honest visits to the actual extracted path component. -/

set_option maxRecDepth 4096
@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

/-- Every range-valid path context admits a satisfying actual frame for arbitrary
public parameters, digests, sibling and child results in the other input words. -/
theorem CertifiedPathStep.honest_frame {program : CheckedProgram}
    (certificate : CertifiedPathStep program) (data : Fin 15 → Nat) (context : Nat)
    (contextBound : context < 2^38) :
    ((pathStep certificate.rows).toConcrete bus).boolean.Holds
      (natFrame (pathValues data context)) := by
  funext row
  change Fin certificate.rows.size at row
  have checked := certificate.allRows row
  have rowBound : row.val < 254 := by rw [← certificate.rowCount]; exact row.isLt
  apply (sameRow_equation_iff certificate.rows[row.val] (pathCanonicalRow row.val) checked _).mpr
  exact pathCanonicalRows_honest data context contextBound row.val rowBound

/-- The row-complete assignment extends to encoded call/return messages. Child
claims are unconstrained at this local layer and are authenticated by bus balance. -/
theorem CertifiedPathStep.honest_visit {program : CheckedProgram}
    (certificate : CertifiedPathStep program) (width : 5 ≤ bus)
    (data : Fin 15 → Nat) (context : Nat) (contextBound : context < 2^38) :
    ∃ ports : AbstractPermCS.Ports (Message bus) 2 1,
      ((pathStep certificate.rows).toConcrete bus).toAbstract.relation ports ∧
      (ports.receive 0 ⟨4,by omega⟩).toNat = context := by
  let values := pathValues data context
  let frame := natFrame values
  obtain ⟨sent,received,sentEq,receivedEq⟩ := (pathStep certificate.rows).ports_exist bus frame
  let ports : AbstractPermCS.Ports (Message bus) 2 1 := ⟨sent,received⟩
  refine ⟨ports,?_,?_⟩
  · refine ⟨frame,certificate.honest_frame data context contextBound,?_,sentEq,receivedEq⟩
    funext row
    exact Fin.elim0 row
  · have equation := congrFun receivedEq ((0 : Fin 1),⟨4,by omega⟩)
    change evalWord (bitRange 128 38) frame.toField = word_to_F128 (ports.receive 0 ⟨4,by omega⟩) at equation
    have decoded := word_to_F128_injective
      ((bitRange_sliceWord frame 128 38 (by decide) (by decide)).symm.trans equation)
    rw [← decoded]
    exact natFrame_sliceWord values (2 : Fin 15) 38 (by decide) contextBound

end RCSModel.XMSS.Production
