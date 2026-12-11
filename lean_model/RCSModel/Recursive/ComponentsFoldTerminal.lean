module

public import RCSModel.Recursive.ComponentsFoldRoot

/-! Matrix-fold terminal rows of the pinned recursive root. The tensor has
43 variables and the Keccak matrix has 22. Its extra 21 coordinates
contribute the zero-padding factor `∏ (1+rᵢ)`. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production LeanVM.Parameters

def contiguousPair (i : Nat) := pairForm i (i+1)
def paddingFactor (i : Nat) : NativeForm := {contiguousPair i with constant := (1,0)}
def terminalRelation : NativeForm :=
  { terms := (contiguousPair 680).terms ++ (contiguousPair 682).terms ++ (contiguousPair 726).terms }

def FoldTerminalRows (r : R1cs) : Prop :=
  r.bitWords=0 ∧ r.native[45]? = some #[contiguousPair 155,contiguousPair 91,contiguousPair 682] ∧
  r.native[46]? = some #[contiguousPair 157,contiguousPair 137,contiguousPair 684] ∧
  (∀ j : Fin 21, r.native[47+j.val]? = some #[contiguousPair (684+2*j.val),
    paddingFactor (49+2*j.val),contiguousPair (686+2*j.val)]) ∧
  r.native[68]? = some #[{},{},terminalRelation]

instance (r : R1cs) : Decidable (FoldTerminalRows r) := by unfold FoldTerminalRows; infer_instance

def certifyFoldTerminal (root : CertifiedFoldRoot source) : Except String (PLift (FoldTerminalRows root.root.component)) :=
  if checked : FoldTerminalRows root.root.component then .ok ⟨checked⟩
  else .error "recursive fold-terminal native constraints changed"

private def row_of_lookup {r : R1cs} {a b d : NativeForm} {i : Nat}
    (h : r.native[i]? = some #[a,b,d]) : NativeRule r a b d := by
  have bound : i < r.native.size := (Array.getElem_of_getElem? h).1
  exact ⟨⟨i,bound⟩,Option.some.inj ((Array.getElem?_eq_getElem bound).symm.trans h)⟩

theorem fold_terminal_frame {r : R1cs} (rows : FoldTerminalRows r) (frame : Frame (64*r.witnessWords))
    (holds : (r.toConcrete bus).field.Holds frame.toField) :
    let pair := fieldPair (readNative 0 (wordsOfFrame frame))
    pair 680 = pair 155 * pair 91 +
      pair 157 * pair 137 * ∏ i ∈ Finset.range 21, (1 + pair (49+2*i)) := by
  obtain ⟨prefixZero,t,k,padding,last⟩ := rows
  let words := wordsOfFrame frame
  let pair := fieldPair (readNative 0 words)
  let v := nativeFormValue 0 words
  have plain (i : Nat) : v (contiguousPair i) = pair i := pairForm_eval 0 _ _ _
  have biased (i : Nat) : v (paddingFactor i) = 1+pair i := by
    rw [← plain]
    simp [v,paddingFactor,contiguousPair,pairForm,nativeFormValue,show coefficient (1,0)=1 from rfl,
      show coefficient (0,0)=0 from rfl,add_comm]
  have product {a b d : NativeForm} {i : Nat} (row : r.native[i]? = some #[a,b,d]) : v a * v b = v d := by
    have h := (row_of_lookup row).equation frame holds
    simpa only [prefixZero,v,words] using h
  have tensor := product t
  have keccak := product k
  simp only [plain] at tensor keccak
  have padded (m : Nat) (hm : m ≤ 21) : pair (684+2*m) =
      pair 684 * ∏ i ∈ Finset.range m, (1+pair (49+2*i)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have eq := product (padding ⟨m,by omega⟩)
      simp only [Fin.val_mk,plain,biased] at eq
      rw [show 684+2*(m+1)=686+2*m by omega,← eq,ih (by omega),Finset.prod_range_succ,mul_assoc]
  have mix : v terminalRelation = pair 680 + pair 682 + pair 726 := by
    simp [v,terminalRelation,contiguousPair,pair,fieldPair,nativeFormValue,pairForm,
      show coefficient (1,0)=1 from rfl,show coefficient (0,0)=0 from rfl,
      show coefficient (0,1)=y by change E.ofLimbs 0 1 = y; simp [ofLimbs_eq]]
    ring
  have zero : v {} = 0 := by simp [v,nativeFormValue,show coefficient (0,0)=0 from rfl]
  have endEq := product last
  rw [zero,zero_mul,mix,add_assoc] at endEq
  have final := CharTwo.add_eq_zero.mp endEq.symm
  have pad : pair 726 = _ := padded 21 (by decide)
  rw [pad,← tensor,← keccak] at final
  exact final

end RCSModel.Recursive.Components
