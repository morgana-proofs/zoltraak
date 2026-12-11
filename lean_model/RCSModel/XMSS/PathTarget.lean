module

public import RCSModel.XMSS.PathStep
public import RCSModel.XMSS.BitFormOps

@[expose] public section
namespace RCSModel.XMSS.Production

set_option maxRecDepth 4096

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

theorem path_target_evaluation (frame : Frame 960) :
    evalWord (.affine pathTargetForms) frame.toField =
      if frame ⟨581,by decide⟩ = 0 then word_to_F128 11 else word_to_F128 12 := by
  rw [affine_port_evaluation]
  have term (value : Bool) : evalBitForm ⟨value,#[581]⟩ frame =
      frame ⟨581,by decide⟩ + if value then 1 else 0 := singleton_eval ⟨581,by decide⟩ frame value
  change basis 0 * embedF2 (evalBitForm ⟨true,#[581]⟩ frame) +
    (basis 1 * embedF2 (evalBitForm ⟨true,#[581]⟩ frame) +
      (basis 2 * embedF2 (evalBitForm ⟨false,#[581]⟩ frame) +
        (basis 3 * embedF2 (evalBitForm ⟨true,#[]⟩ frame) + 0))) = _
  rw [term true,term false,evalBitForm_constant]
  have values : ∀ value : ZMod 2, value = 0 ∨ value = 1 := by decide
  rcases values (frame ⟨581,by decide⟩) with zero | one
  · have code : (11 : UInt64) = 1 ^^^ 2 ^^^ 8 := by decide
    simp only [zero,↓reduceIte]
    rw [code,word_xor,word_xor]
    change frame (581 : Fin 960) = 0 at zero
    simp [embedF2_eq,basis,add_assoc]
  · have code : (12 : UInt64) = 4 ^^^ 8 := by decide
    have notZero : frame ⟨581,by decide⟩ ≠ 0 := by rw [one]; decide
    simp only [notZero,↓reduceIte]
    rw [code,word_xor]
    change frame (581 : Fin 960) = 1 at one
    simp [one,embedF2_eq,basis,show (1 : ZMod 2)+1=0 by decide]

/-- The actual path controller can only call the next path step or its terminal. -/
theorem pathStep_targets {rows} (width : 2 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : ((pathStep rows).toConcrete bus).toAbstract.relation ports) :
    ports.send 1 ⟨1,by omega⟩ = 11 ∨ ports.send 1 ⟨1,by omega⟩ = 12 := by
  obtain ⟨frame,_,_,sent,_⟩ := valid
  change Frame 960 at frame
  have equation := congrFun sent ((1 : Fin 2),⟨1,by omega⟩)
  change evalWord (.affine pathTargetForms) frame.toField = _ at equation
  rw [path_target_evaluation] at equation
  split_ifs at equation
  · exact Or.inl (word_to_F128_injective equation.symm)
  · exact Or.inr (word_to_F128_injective equation.symm)

/-- The terminal selector is read from the level in the outgoing authenticated context. -/
theorem pathStep_target_context {rows} (width : 5 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : ((pathStep rows).toConcrete bus).toAbstract.relation ports) :
    ports.send 1 ⟨1,by omega⟩ =
      if (ports.send 1 ⟨4,by omega⟩).toNat.testBit 38 then 12 else 11 := by
  obtain ⟨frame,_,_,sent,_⟩ := valid
  change Frame 960 at frame
  have targetProjection := congrFun sent ((1 : Fin 2),⟨1,by omega⟩)
  have contextProjection := congrFun sent ((1 : Fin 2),⟨4,by omega⟩)
  change evalWord (.affine pathTargetForms) frame.toField = _ at targetProjection
  change evalWord (.affine (Array.ofFn pathContextForms)) frame.toField = _ at contextProjection
  have context := word_to_F128_injective
    ((affine_port_word (Array.ofFn pathContextForms) frame (by simp)).symm.trans contextProjection)
  have bit := affineWord_getLsb (Array.ofFn pathContextForms) frame ⟨38,by decide⟩ (by simp)
  change (affineWord (Array.ofFn pathContextForms) frame).toNat.testBit 38 = _ at bit
  rw [context] at bit
  change (ports.send 1 ⟨4,by omega⟩).toNat.testBit 38 =
    decide (evalBitForm ⟨false,#[581]⟩ frame ≠ 0) at bit
  simp only [evalBitForm_single frame 581 (by decide) false] at bit
  rw [path_target_evaluation] at targetProjection
  by_cases zero : frame ⟨581,by decide⟩ = 0
  · simp only [zero,↓reduceIte] at targetProjection
    change frame (581 : Fin 960) = 0 at zero
    have no : (ports.send 1 ⟨4,by omega⟩).toNat.testBit 38 = false := by
      simpa [zero] using bit
    rw [no]
    exact word_to_F128_injective targetProjection.symm
  · simp only [zero,↓reduceIte] at targetProjection
    change frame (581 : Fin 960) ≠ 0 at zero
    have yes : (ports.send 1 ⟨4,by omega⟩).toNat.testBit 38 = true := by
      simpa [zero] using bit
    rw [yes]
    exact word_to_F128_injective targetProjection.symm

end RCSModel.XMSS.Production
