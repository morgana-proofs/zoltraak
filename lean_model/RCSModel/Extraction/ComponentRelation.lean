module

public import RCSModel.Extraction.PortRows
public import RCSModel.Extraction.BooleanRead

/-! A compiled ordinary component visit and its concrete PermCS relation.
Native gates, Boolean gates and both bus sides read one array of words. -/

@[expose] public section
namespace RCSModel.Extraction.PermCS.NativeAgreement

open RCSModel.R1CSKeccakPermCS

theorem wordsOfFrame_frameOfWords {n : Nat} (w : Fin n → UInt64) : wordsOfFrame (frameOfWords w) = w := by
  funext i
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  let bit : Fin 64 := ⟨b,hb⟩
  change (packedFrame _).toBitVec.getLsb bit = (w i).toBitVec.getLsb bit
  rw [packedFrame,packedBits_getLsb]
  have wi : (64*i.val+bit.val)/64 = i.val := by omega
  have bi : (64*i.val+bit.val)%64 = bit.val := by omega
  simp only [frameOfWords,physicalBit,wi,bi,dite_eq_left i.isLt,wordFrame]
  cases (w i).toBitVec.getLsb bit <;> simp

def rowValue {n : Nat} (prefixWords : Nat) (w : Fin n → UInt64) (entries : List Entry) : F128 :=
  (entries.map (sparseValue (readNative prefixWords w))).sum

private theorem bool_form {n : Nat} (w : Fin n → UInt64) (form : BitForm) (p id side row : Nat)
    (small : p ≤ n) (fits : ∀ i ∈ form.terms.toList, i < 64*p) :
    rowValue p w (lowerBooleanForm id side row form) = embedF2 (evalBitForm form (frameOfWords w)) := by
  have terms := evalBitForm_read form (frameOfWords w) (physicalBit w) (by
    intro i hi
    have := fits _ hi
    exact ⟨⟨i,by omega⟩,rfl,rfl⟩)
  rw [terms,map_add,map_list_sum, List.map_map]
  have constant : (((if form.constant then emit id (3+side) row none 1 else []).map
      (sparseValue (readNative p w))).sum) = embedF2 form.affineConstant := by
    cases h : form.constant <;> simp [h,BitForm.affineConstant,emit_eval]
  simp only [rowValue,lowerBooleanForm,List.map_append,List.sum_append,constant]
  rw [add_comm]
  apply congrArg (· + _)
  generalize form.terms.toList = cs at fits ⊢
  induction cs with
  | nil => simp
  | cons i cs ih =>
    have hi := fits i (by simp)
    simp only [List.flatMap_cons,List.map_append,List.sum_append,emit_eval,Option.elim,one_mul,
      List.map_cons,List.sum_cons]
    apply congrArg₂ (· + ·)
    · simp [readNative,hi,embedF2_eq]
    · exact ih (fun j mem ↦ fits j (List.mem_cons_of_mem i mem))

theorem boolean_entries {cfg : ProgramConfig} (c : R1cs) (valid : c.WellFormed cfg)
    (w : Fin c.witnessWords → UInt64) (id : Nat) (side : Fin 3) (row : Fin c.boolean.size) :
    rowValue c.bitWords w (lowerBooleanForm id side row ((c.boolean[row]).getD side.val {})) =
      embedF2 ((c.booleanMatrix side).eval (frameOfWords w) row) := by
  apply bool_form _ _ _ _ _ _ valid.2.2.2.1
  have all := valid.2.2.2.2.2.1
  simp only [Array.all_eq_true',Bool.and_eq_true,beq_iff_eq] at all
  have h := all c.boolean[row] (Array.getElem_mem row.isLt)
  have si : side.val < c.boolean[row].size := by rw [h.1]; exact side.isLt
  have hv := h.2 c.boolean[row][side.val] (Array.getElem_mem si)
  simp only [BitForm.valid,Array.all_eq_true',Bool.and_eq_true,decide_eq_true_eq] at hv
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem si,Option.getD_some]
  exact fun i mem ↦ (hv i (Array.mem_toList_iff.mp mem)).1

def nativeAt (c : R1cs) (id side : Nat) (w : Fin c.witnessWords → UInt64) (r : Fin c.native.size) : F128 :=
  rowValue c.bitWords w (lowerNativeForm id side r ((c.native[r]).getD side {}))

def booleanAt (c : R1cs) (id side : Nat) (w : Fin c.witnessWords → UInt64) (r : Fin c.boolean.size) : F128 :=
  rowValue c.bitWords w (lowerBooleanForm id side r ((c.boolean[r]).getD side {}))

def portAt {cfg : ProgramConfig} (c : R1cs) (layout : Layout) (id : Nat)
    (w : Fin c.witnessWords → UInt64) (receive : Bool)
    (r : Fin (if receive then c.receives else c.sends).size × Fin cfg.bus_words) : F128 :=
  let ports := if receive then c.receives else c.sends
  rowValue c.bitWords w (lowerPort id (if receive then 7 else 6)
    (r.1.val*2^cfg.log_bus_words+r.2.val) layout (ports[r.1].getD r.2.val (.constant 0)))

def Visit {cfg : ProgramConfig} (c : R1cs) (layout : Layout) (id : Nat)
    (w : Fin c.witnessWords → UInt64) (ports : AbstractPermCS.Ports (Message cfg.bus_words) c.sends.size c.receives.size) : Prop :=
  (∀ r, booleanAt c id 0 w r * booleanAt c id 1 w r = booleanAt c id 2 w r) ∧
  (∀ r, nativeAt c id 0 w r * nativeAt c id 1 w r = nativeAt c id 2 w r) ∧
  (∀ r, portAt (cfg := cfg) c layout id w false r = word_to_F128 (ports.send r.1 r.2)) ∧
  (∀ r, portAt (cfg := cfg) c layout id w true r = word_to_F128 (ports.receive r.1 r.2))

/-- Equivalence of the actual local relation and all eight compiled matrix
channels. The same word array witnesses every channel in both directions. -/
theorem visit_iff {cfg : ProgramConfig} (c : R1cs) (valid : c.WellFormed cfg)
    (layout : Layout) (same : layoutAgrees (.r1cs c) layout = true) (id : Nat)
    (p : AbstractPermCS.Ports (Message cfg.bus_words) c.sends.size c.receives.size) :
    (∃ w, Visit (cfg := cfg) c layout id w p) ↔ (c.toConcrete cfg.bus_words).toAbstract.relation p := by
  have onFrame (z : Frame (64*c.witnessWords)) :
      Visit (cfg := cfg) c layout id (wordsOfFrame z) p ↔
        (c.toConcrete cfg.bus_words).boolean.Holds z ∧ (c.toConcrete cfg.bus_words).field.Holds z.toField ∧
        (c.toConcrete cfg.bus_words).L.eval z.toField = (fun r ↦ word_to_F128 (p.send r.1 r.2)) ∧
        (c.toConcrete cfg.bus_words).R.eval z.toField = (fun r ↦ word_to_F128 (p.receive r.1 r.2)) := by
    have b (s : Fin 3) (r : Fin c.boolean.size) :
        booleanAt c id s.val (wordsOfFrame z) r = embedF2 ((c.booleanMatrix s.val).eval z r) := by
      simpa only [frameOfWords_wordsOfFrame,booleanAt] using boolean_entries c valid (wordsOfFrame z) id s r
    have n (s : Nat) (r : Fin c.native.size) :
        nativeAt c id s (wordsOfFrame z) r = (c.nativeMatrix s).eval z.toField r := nativeEntries_eval c s id r z
    have ports (right : Bool) (r : Fin (if right then c.receives else c.sends).size × Fin cfg.bus_words) :
        portAt (cfg := cfg) c layout id (wordsOfFrame z) right r =
          (portMatrix (if right then c.receives else c.sends) c.witnessWords cfg.bus_words).eval z.toField r :=
      port_matrix c valid layout same z right id r.1 r.2
    simp only [Visit,R1csMatrices.Holds,R1cs.toConcrete,funext_iff,n,ports,
      show (0 : Nat) = (0 : Fin 3).val from rfl,show (1 : Nat) = (1 : Fin 3).val from rfl,
      show (2 : Nat) = (2 : Fin 3).val from rfl,b,← map_mul,embedF2.injective.eq_iff]
    rfl
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨frameOfWords w,(onFrame _).mp ?_⟩
    simpa only [wordsOfFrame_frameOfWords] using hw
  · rintro ⟨z,hz⟩
    exact ⟨wordsOfFrame z,(onFrame z).mpr hz⟩

end RCSModel.Extraction.PermCS.NativeAgreement
