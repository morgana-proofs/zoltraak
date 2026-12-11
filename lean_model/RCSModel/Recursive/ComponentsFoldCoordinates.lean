module

public import RCSModel.Recursive.ComponentsFoldOutput
public import RCSModel.Recursive.FoldRequests

/-! The Keccak point in OUTPUT must be the 22-coordinate prefix of the
single 43-coordinate sumcheck point. All 44 public limbs are constrained. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production LeanVM.Parameters

def FoldCommonPoint (r : R1cs) (t : 2 ≤ r.receives.size) : Prop :=
  ∀ i : Fin 44,
    r.native[1+i.val]? = some #[{},{},flagForm #[5+i.val,93+i.val]] ∧
    r.receives[0].getD (6+i.val) (.constant 0) = .witness (5+i.val) ∧
    r.receives[0].getD (94+i.val) (.constant 0) = .witness (93+i.val)

instance (r : R1cs) (t : 2 ≤ r.receives.size) : Decidable (FoldCommonPoint r t) := by
  unfold FoldCommonPoint
  infer_instance

def certifyFoldCommonPoint (root : CertifiedFoldRoot source) :
    Except String (PLift (FoldCommonPoint root.root.component root.receives)) :=
  if checked : FoldCommonPoint root.root.component root.receives then .ok ⟨checked⟩
  else .error "recursive fold output point-sharing constraints changed"

theorem fold_common_point {r : R1cs} {t} (rows : FoldTerminalRows r) (shared : FoldCommonPoint r t)
    (width : 140 ≤ bus) (p : AbstractPermCS.Ports (Message bus) r.sends.size r.receives.size)
    (valid : (r.toConcrete bus).toAbstract.relation p) (i : Fin 22) :
    let out := p.receive ⟨0,by omega⟩
    messageField out (6+2*i.val) (by omega) = messageField out (94+2*i.val) (by omega) := by
  obtain ⟨frame,_,holds,_,received⟩ := frame_port_bindings r p valid
  let slot : Fin r.receives.size := ⟨0,by omega⟩
  have flat (j : Fin 44) : p.receive slot ⟨6+j.val,by omega⟩ = p.receive slot ⟨94+j.val,by omega⟩ := by
    obtain ⟨row,left,right⟩ := shared j
    have eq : nativeFormValue r.bitWords (wordsOfFrame frame) {} * nativeFormValue r.bitWords (wordsOfFrame frame) {} =
        nativeFormValue r.bitWords (wordsOfFrame frame) (flagForm #[5+j.val,93+j.val]) := by
      have h := Array.getElem_of_getElem? row
      exact native_row_equation r ⟨1+j.val,h.1⟩ _ _ _ (Option.some.inj ((Array.getElem?_eq_getElem h.1).symm.trans row)) frame holds
    have zero : nativeFormValue 0 (wordsOfFrame frame) {} = 0 := by
      simp [nativeFormValue,show coefficient (0,0)=0 from rfl]
    rw [rows.1,zero,zero_mul,flagForm_eval] at eq
    simp only [Array.toList_append,List.map_append,List.sum_append] at eq
    have same : readNative 0 (wordsOfFrame frame) (5+j.val) = readNative 0 (wordsOfFrame frame) (93+j.val) :=
      CharTwo.add_eq_zero.mp (by simpa using eq.symm)
    have lo := received slot (⟨6+j.val,by omega⟩ : Fin bus)
    have hi := received slot (⟨94+j.val,by omega⟩ : Fin bus)
    simp only [slot,Fin.val_mk,left,right,witnessWord_nativeRead] at lo hi
    exact word_to_F128_injective (lo.symm.trans (same.trans hi))
  apply messageField_eq_of_limbs
  intro j
  simpa only [Fin.val_mk,Nat.add_assoc] using flat ⟨2*i.val+j.val,by omega⟩

end RCSModel.Recursive.Components
