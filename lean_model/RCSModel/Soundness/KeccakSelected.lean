module

public import RCSModel.Soundness.KeccakFirstQuery

/-! Static and dynamic bounds for the component chosen by `readPrefix`. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakOutput

open LeanVM.Protocol.Verifier RCSModel.Standalone

def Selected (s : Standalone.Layout) (id : Nat) (c : Component) (n : UInt32) : Prop :=
  (s.key.components.zip s.statement.counts).zipIdx.find?
    (fun ((k,count),_) ↦ k.keccak && count != 0) = some ((c,n),id)

structure Active (s : Standalone.Layout) (id : Nat) (c : Component) (n : UInt32) : Prop where
  component : s.key.components[id]? = some c
  count : s.statement.counts.getD id 0 = n
  keccak : c.keccak = true
  fitsBus : 52 ≤ s.key.tupleWords
  fitsWire : 13 ≤ s.key.inputBits
  fitsInstance : log2Ceil n.toNat ≤ s.header.instanceBits.toNat
  fitsId : id < 2^s.key.componentBits

private theorem logarithm_bound {v k : Nat} (fits : v ≤ 2^k) : log2Ceil v ≤ k := by
  unfold log2Ceil bitLength
  split
  · omega
  · rename_i hv
    have := (Nat.log2_lt hv).mpr (by omega : v-1 < 2^k)
    omega

theorem active_of_selected {s : Standalone.Layout} (keyOk : s.key.admissible = true) (ok : s.valid = true)
    {id : Nat} {c : Component} {n : UInt32} (selected : Selected s id c n) : Active s id c n := by
  have matchKey := List.find?_some selected
  have ki : c.keccak = true := (Bool.and_eq_true_iff.mp matchKey).1
  obtain ⟨bound,raw⟩ := List.mem_zipIdx' (List.mem_of_find?_eq_some selected)
  simp only [List.length_zip] at bound
  have ci : id < s.key.components.length := bound.trans_le (Nat.min_le_left _ _)
  have ni : id < s.statement.counts.length := bound.trans_le (Nat.min_le_right _ _)
  rw [List.getElem_zip] at raw
  have ce : c = s.key.components[id] := congrArg Prod.fst raw
  have ne : n = s.statement.counts[id] := congrArg Prod.snd raw
  have nk : n ∈ s.statement.counts := ne ▸ List.getElem_mem ni
  have ck : c ∈ s.key.components := ce ▸ List.getElem_mem ci
  simp only [Key.admissible,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at keyOk
  have capacity := keyOk.1.1.1.1.1.1.1.1.1.1
  have info := keyOk.1.1.2 c ck
  simp [Key.componentAdmissible,ki] at info
  simp only [Layout.valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  exact ⟨by simp [List.getElem?_eq_getElem ci,ce],by rw [List.getD_eq_getElem _ _ ni,ne],
    ki,by grind,by grind,logarithm_bound (ok.1.1.1.1.1.1.2 n nk),ci.trans_le capacity⟩

theorem count_fits_pack (n : Nat) : n ≤ 16*2^(log2Ceil n-4) := by
  have fits := le_two_pow_log2Ceil n
  by_cases enough : 4 ≤ log2Ceil n
  · have dims : 4+(log2Ceil n-4) = log2Ceil n := by omega
    change n ≤ 2^4 * 2^(log2Ceil n-4)
    rwa [← pow_add,dims]
  · have small := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : log2Ceil n ≤ 4)
    have gap : log2Ceil n-4 = 0 := by omega
    simpa [gap] using fits.trans small

end RCSModel.Soundness.KeccakOutput
end
