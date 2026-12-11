module

public import RCSModel.XMSS.AddRowsComplete
public import RCSModel.XMSS.BatchController
public import RCSModel.XMSS.NatFrameSlices
public import RCSModel.Extraction.PortLowering

/-! Honest five-word visits for the actual batch controller. -/

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

def batchValues (address remaining : Nat) (done : Bool) : Fin 5 → Nat :=
  fun i => if i.val = 0 then address else if i.val = 1 then remaining+1
    else if i.val = 2 then remaining else if i.val = 3 then address+1 else done.toNat

def RowSatisfied {wires} (frame : Frame wires) (forms : Array BitForm) : Prop :=
  evalBitForm (forms.getD 0 {}) frame * evalBitForm (forms.getD 1 {}) frame = evalBitForm (forms.getD 2 {}) frame

private theorem zeroRow_satisfied {wires} (frame : Frame wires) (column : Fin wires)
    (zero : frame column = 0) : RowSatisfied frame (zeroRow column.val) := by
  change evalBitForm {} frame * evalBitForm {} frame = evalBitForm ⟨false,#[column.val]⟩ frame
  have term := singleton_eval column frame false
  change evalBitForm ⟨false,#[column.val]⟩ frame = frame column+0 at term
  rw [evalBitForm_zero,zero_mul,term,zero,add_zero]

/-- All259 semantic row classes hold on the honest word assignment. -/
theorem batchCanonicalRows_honest (address remaining : Nat) (done : Bool)
    (addressBound : address+1 < 2^32) (countBound : remaining+1 < 2^32)
    (row : Nat) (rowBound : row < 259) :
    RowSatisfied (natFrame (batchValues address remaining done)) (batchCanonicalRow row) := by
  let values := batchValues address remaining done
  let frame := natFrame values
  have remainingBound : remaining < 2^32 := by omega
  have oldAddressBound : address < 2^32 := by omega
  have oneBound : 1 < 2^32 := by decide
  have bit (source : Fin 5) (i : Nat) (hi : i < 32) :=
    natFrame_wordBitForm values source 32 (by decide) i hi
  have countRows := addRows_complete (by decide : 0 < 32)
    (wordBitForm 128 32) (constantBitForm 1) (wordBitForm 64 32) frame
    (fun i hi => bit ⟨2,by decide⟩ i hi)
    (fun i _ => constantBitForm_eval frame 1 i)
    (fun i hi => bit ⟨1,by decide⟩ i hi)
    remainingBound oneBound countBound rfl
  have addressRows := addRows_complete (by decide : 0 < 32)
    (wordBitForm 0 32) (constantBitForm 1) (wordBitForm 192 32) frame
    (fun i hi => bit ⟨0,by decide⟩ i hi)
    (fun i _ => constantBitForm_eval frame 1 i)
    (fun i hi => bit ⟨3,by decide⟩ i hi)
    oldAddressBound oneBound addressBound rfl
  have high (source : Fin 5) (bound : values source < 2^32) (i : Fin 64) (hi : 32 ≤ i.val) :=
    natFrame_high_bit values source 32 bound i hi
  by_cases a : row < 32
  · simp [batchCanonicalRow,a,↓reduceIte]
    apply zeroRow_satisfied frame ⟨160+row,by omega⟩
    have zero := high ⟨2,by decide⟩ remainingBound ⟨32+row,by omega⟩ (by change 32 ≤ 32+row; omega)
    convert zero using 1
    congr 1
    apply Fin.ext
    dsimp only
    omega
  · by_cases b : row < 64
    · simp [batchCanonicalRow,a,b,↓reduceIte]
      exact zeroRow_satisfied frame ⟨64+row,by omega⟩ (high ⟨1,by decide⟩ countBound ⟨row,b⟩ (by change 32 ≤ row; omega))
    · by_cases c : row < 97
      · simpa [batchCanonicalRow,a,b,c,RowSatisfied] using countRows ⟨row-64,by omega⟩
      · by_cases d : row < 129
        · simp [batchCanonicalRow,a,b,c,d,↓reduceIte,↓reduceDIte]
          apply zeroRow_satisfied frame ⟨row-65,by omega⟩
          have zero := high ⟨0,by decide⟩ oldAddressBound ⟨row-65,by omega⟩ (by change 32 ≤ row-65; omega)
          convert zero using 1
          congr 1
          apply Fin.ext
          dsimp only
          omega
        · by_cases e : row < 161
          · simp [batchCanonicalRow,a,b,c,d,e,↓reduceIte,↓reduceDIte]
            apply zeroRow_satisfied frame ⟨95+row,by omega⟩
            have zero := high ⟨3,by decide⟩ addressBound ⟨row-97,by omega⟩ (by change 32 ≤ row-97; omega)
            convert zero using 1
            congr 1
            apply Fin.ext
            dsimp only
            omega
          · by_cases f : row < 194
            · simpa [batchCanonicalRow,a,b,c,d,e,f,RowSatisfied] using addressRows ⟨row-161,by omega⟩
            · by_cases g : row < 257
              · simp [batchCanonicalRow,a,b,c,d,e,f,g,↓reduceIte,↓reduceDIte]
                apply zeroRow_satisfied frame ⟨63+row,by omega⟩
                have doneBound : values ⟨4,by decide⟩ < 2^1 := by cases done <;> simp [values,batchValues]
                have zero := natFrame_high_bit values ⟨4,by decide⟩ 1 doneBound ⟨row-193,by omega⟩ (by change 1 ≤ row-193; omega)
                convert zero using 1
                congr 1
                apply Fin.ext
                dsimp only
                omega
              · have tail : row = 257 ∨ row = 258 := by omega
                have term (value : Bool) : evalBitForm ⟨value,#[256]⟩ frame =
                    frame ⟨256,by decide⟩ + if value then 1 else 0 :=
                  singleton_eval (⟨256,by decide⟩ : Fin 320) frame value
                rcases tail with h | h <;>
                  simp [batchCanonicalRow,h,RowSatisfied]
                · change evalBitForm ⟨true,#[256]⟩ frame * evalBitForm ⟨false,#[256]⟩ frame = evalBitForm {} frame
                  rw [term true,term false,evalBitForm_zero]
                  cases done <;> norm_num [frame,values,natFrame,batchValues,bitField]; decide
                · change evalBitForm ⟨false,#[256]⟩ frame * evalBitForm ⟨true,#[256]⟩ frame = evalBitForm {} frame
                  rw [term false,term true,evalBitForm_zero]
                  cases done <;> norm_num [frame,values,natFrame,batchValues,bitField]; decide

/-- Honest witness completeness for all actual controller rows, including range checks. -/
theorem CertifiedBatchController.honest_frame {program : CheckedProgram}
    (certificate : CertifiedBatchController program) (address remaining : Nat) (done : Bool)
    (addressBound : address+1 < 2^32) (countBound : remaining+1 < 2^32) :
    ((batchNext certificate.rows).toConcrete bus).boolean.Holds
      (natFrame (batchValues address remaining done)) := by
  funext row
  change Fin certificate.rows.size at row
  have checked := certificate.allRows row
  have rowBound : row.val < 259 := by rw [← certificate.rowCount]; exact row.isLt
  have honest := batchCanonicalRows_honest address remaining done addressBound countBound row.val rowBound
  apply (sameRow_equation_iff certificate.rows[row.val] (batchCanonicalRow row.val) checked _).mpr
  exact honest

/-- An honest actual controller visit exists with the requested incoming words. -/
theorem CertifiedBatchController.honest_visit {program : CheckedProgram}
    (certificate : CertifiedBatchController program) (width : 4 ≤ bus)
    (address remaining : Nat) (done : Bool)
    (addressBound : address+1 < 2^32) (countBound : remaining+1 < 2^32) :
    ∃ ports : AbstractPermCS.Ports (Message bus) 2 1,
      ((batchNext certificate.rows).toConcrete bus).toAbstract.relation ports ∧
      (ports.receive 0 ⟨2,by omega⟩).toNat = address ∧
      (ports.receive 0 ⟨3,by omega⟩).toNat = remaining+1 ∧
      ports.send 1 ⟨1,by omega⟩ = if done then 2 else 1 := by
  let values := batchValues address remaining done
  let frame := natFrame values
  obtain ⟨sent,received,sentEq,receivedEq⟩ := (batchNext certificate.rows).ports_exist bus frame
  let ports : AbstractPermCS.Ports (Message bus) 2 1 := ⟨sent,received⟩
  refine ⟨ports, ?_, ?_, ?_, ?_⟩
  · refine ⟨frame,certificate.honest_frame address remaining done addressBound countBound,?_,sentEq,receivedEq⟩
    funext row
    exact Fin.elim0 row
  · have equation := congrFun receivedEq ((0 : Fin 1),⟨2,by omega⟩)
    change evalWord (bitRange 0 32) frame.toField = word_to_F128 (ports.receive 0 ⟨2,by omega⟩) at equation
    have decoded := word_to_F128_injective
      ((bitRange_sliceWord frame 0 32 (by decide) (by change 32 ≤ 320; decide)).symm.trans equation)
    rw [← decoded]
    exact natFrame_sliceWord values ⟨0,by decide⟩ 32 (by decide) (by change address < 2^32; omega)
  · have equation := congrFun receivedEq ((0 : Fin 1),⟨3,by omega⟩)
    change evalWord (bitRange 64 32) frame.toField = word_to_F128 (ports.receive 0 ⟨3,by omega⟩) at equation
    have decoded := word_to_F128_injective
      ((bitRange_sliceWord frame 64 32 (by decide) (by change 96 ≤ 320; decide)).symm.trans equation)
    rw [← decoded]
    exact natFrame_sliceWord values ⟨1,by decide⟩ 32 (by decide) countBound
  · have equation := congrFun sentEq ((1 : Fin 2),⟨1,by omega⟩)
    change evalWord (batchSelector 256) frame.toField = word_to_F128 (ports.send 1 ⟨1,by omega⟩) at equation
    rw [batchSelector_eval frame (⟨256,by decide⟩ : Fin 320)] at equation
    apply word_to_F128_injective
    rw [← equation]
    cases done <;> simp [frame,values,natFrame,batchValues,bitField]

end RCSModel.XMSS.Production
