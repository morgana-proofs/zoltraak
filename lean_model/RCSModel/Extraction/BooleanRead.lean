module

public import RCSModel.Extraction.BooleanRows

@[expose] public section
namespace RCSModel.Extraction.PermCS

open RCSModel.R1CSKeccakPermCS

/-- Evaluation on a valid sparse source needs only the bits mentioned by that
row. This formulation applies directly to a decoded array of indices. -/
theorem evalBitForm_read {n : Nat} (form : BitForm) (frame : Frame n) (read : Nat → ZMod 2)
    (columns : ∀ i ∈ form.terms.toList, ∃ j : Fin n, j.val = i ∧ frame j = read i) :
    evalBitForm form frame = (form.terms.toList.map read).sum + form.affineConstant := by
  let cols := form.terms.toList.attach.map fun i ↦
    (⟨i.val, by obtain ⟨j,eq,_⟩ := columns i.val i.property; exact eq ▸ j.isLt⟩ : Fin n)
  have vals : cols.map Fin.val = form.terms.toList := by simp [cols,List.map_map,Function.comp_def]
  have frames : cols.map frame = form.terms.toList.map read := by
    calc
      cols.map frame = cols.map (read ∘ Fin.val) := by
        apply List.map_congr_left
        intro j hm
        obtain ⟨i,_,hi⟩ := List.mem_map.mp hm
        obtain ⟨k,eq,val⟩ := columns i.val i.property
        have jk : k = j := Fin.ext (eq.trans (congrArg Fin.val hi))
        change frame j = read j.val
        rw [← jk,eq]
        exact val
      _ = _ := by rw [← List.map_map, vals]
  have eq : (⟨form.constant,(cols.map Fin.val).toArray⟩ : BitForm) = form := by
    rw [vals,Array.toArray_toList]
  have formal := evalBitForm_terms cols frame form.constant
  rw [eq,frames] at formal
  exact formal

end RCSModel.Extraction.PermCS
