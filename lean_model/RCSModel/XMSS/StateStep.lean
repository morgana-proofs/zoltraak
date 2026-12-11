module

public import RCSModel.XMSS.SpongeAbsorption

/-! Actual state-bus transition implemented by the full sponge component. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS LeanVM.Semantics

def fullSpongeInput (width : 28 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 2) : KeccakState :=
  Vector.ofFn fun i => if rate : i.val < 17 then
    ports.receive 0 ⟨5+i.val,by omega⟩ ^^^ ports.receive 1 ⟨3+i.val,by omega⟩
  else ports.receive 1 ⟨3+i.val,by omega⟩

/-- The entire state posted by component18 equals one specified absorption and
pinned permutation of its authenticated state/rate inputs. No frame remains in
the statement; the matching exceptional child receipt is the sole child premise. -/
theorem spongeFull_state_step (fits : 52 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 2)
    (valid : (spongeFull.toConcrete bus).toAbstract.relation ports)
    (child : KeccakCall fits (ports.send 0)) :
    ∀ i : Fin 25, ports.send 1 ⟨3+i.val,by omega⟩ =
      (keccakF1600 (fullSpongeInput (by omega) ports))[i.val] := by
  obtain ⟨state,inputs,outputs⟩ := spongeFull_permutation fits ports valid child
  have identify : state = fullSpongeInput (by omega) ports := by
    apply Vector.ext
    intro i hi
    simp only [fullSpongeInput,Vector.getElem_ofFn]
    rw [← inputs ⟨i,hi⟩]
    by_cases rate : i < 17
    · simp only [rate,↓reduceDIte]
      exact spongeFull_absorption (by omega) ports valid ⟨i,rate⟩
    · simp only [rate,↓reduceDIte]
      have lane := spongeFull_capacity (by omega) ports valid (⟨i-17,by omega⟩ : Fin 8)
      have left : 19+(i-17)=2+i := by omega
      have right : 20+(i-17)=3+i := by omega
      simpa only [left,right] using lane
  rw [← identify]
  exact outputs

end RCSModel.XMSS.Production
