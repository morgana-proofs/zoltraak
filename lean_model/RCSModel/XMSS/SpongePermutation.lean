module

public import RCSModel.XMSS.Sponges
public import RCSModel.Soundness.KeccakPermutation

/-! Composition of the actual sponge adapter and exceptional Keccak receipts.
Child validity is explicit here; the global permutation argument is responsible
for supplying the matching child visit. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS LeanVM.Semantics

/-- A child receipt authenticated by the exceptional component. -/
def KeccakCall (fits : 52 ≤ bus) (message : Message bus) : Prop :=
  (keccakComponent 19 fits).relation ⟨Fin.elim0,fun _ => message⟩

/-- Both complete25-lane vectors are read from the authenticated child receipt. -/
theorem KeccakCall.lanes (fits : 52 ≤ bus) (message : Message bus)
    (child : KeccakCall fits message) :
    ∃ state : KeccakState,
      (∀ i : Fin 25, message ⟨2+i.val,by omega⟩ = state[i.val]) ∧
      (∀ i : Fin 25, message ⟨27+i.val,by omega⟩ = (keccakF1600 state)[i.val]) := by
  obtain ⟨state,receipt⟩ := (Soundness.KeccakPermutation.receipt_iff 19 fits _).mp child
  have read (i : Fin 50) : message ⟨2+i.val,by omega⟩ =
      (Fin.append (fun j : Fin 25 => state[j.val])
        (fun j : Fin 25 => (keccakF1600 state)[j.val])) i := by
    have equation := congrFun receipt ⟨2+i.val,by omega⟩
    simp only [Fin.rightpad,show 2+i.val < 52 by omega,↓reduceDIte] at equation
    have index : (⟨2+i.val,by omega⟩ : Fin 52) = i.succ.succ := Fin.ext (by simp; omega)
    rw [index] at equation
    change message ⟨2+i.val,by omega⟩ =
      ((Fin.cons 0 (Fin.cons 19 (Fin.append (fun j : Fin 25 => state[j.val])
        (fun j : Fin 25 => (keccakF1600 state)[j.val])))) : Fin 52 → UInt64) i.succ.succ at equation
    simpa only [Fin.cons_succ] using equation
  refine ⟨state,?_,?_⟩
  · intro i
    simpa only [Fin.append_left,Fin.val_castAdd] using read (i.castAdd 25)
  · intro i
    simpa only [Fin.append_right,Fin.val_natAdd,show 2+(25+i.val)=27+i.val by omega]
      using read (Fin.natAdd 25 i)

/-- The short sponge's returned digest is the first two lanes of the pinned
permutation, applied to precisely the state in its emitted call. -/
theorem spongeShort_permutation (fits : 52 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 1 1)
    (valid : (spongeShort.toConcrete bus).toAbstract.relation ports)
    (child : KeccakCall fits (ports.send 0)) :
    ∃ state : KeccakState,
      (∀ i : Fin 25, ports.send 0 ⟨2+i.val,by omega⟩ = state[i.val]) ∧
      ports.receive 0 ⟨11,by omega⟩ = (keccakF1600 state)[0] ∧
      ports.receive 0 ⟨12,by omega⟩ = (keccakF1600 state)[1] := by
  obtain ⟨state,inputs,outputs⟩ := child.lanes fits _
  have links := spongeShort_output (by omega) ports valid
  refine ⟨state,inputs,?_,?_⟩
  · rw [← links.1]
    exact outputs (0 : Fin 25)
  · rw [← links.2]
    exact outputs (1 : Fin 25)

/-- The full sponge posts every output lane on the state bus, not only its digest. -/
theorem spongeFull_output (width : 52 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 2)
    (valid : (spongeFull.toConcrete bus).toAbstract.relation ports) (i : Fin 25) :
    ports.send 1 ⟨3+i.val,by omega⟩ = ports.send 0 ⟨27+i.val,by omega⟩ := by
  apply sent_sent_same spongeFull ports valid (1 : Fin 2) (0 : Fin 2)
  have bound := i.isLt
  simp (disch := omega) [spongeFull,Array.getD,Array.getElem_append,Array.getElem_ofFn,
    show 3+i.val<28 by omega,show 27+i.val<52 by omega,
    show ¬3+i.val<3 by omega,show ¬27+i.val<2 by omega,
    show ¬27+i.val-2<25 by omega,show 3+i.val-3=i.val by omega,
    show 27+i.val-2-25=i.val by omega]

/-- A matching exceptional child binds the complete next state emitted by full sponge. -/
theorem spongeFull_permutation (fits : 52 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 2)
    (valid : (spongeFull.toConcrete bus).toAbstract.relation ports)
    (child : KeccakCall fits (ports.send 0)) :
    ∃ state : KeccakState,
      (∀ i : Fin 25, ports.send 0 ⟨2+i.val,by omega⟩ = state[i.val]) ∧
      (∀ i : Fin 25, ports.send 1 ⟨3+i.val,by omega⟩ = (keccakF1600 state)[i.val]) := by
  obtain ⟨state,inputs,outputs⟩ := child.lanes fits _
  refine ⟨state,inputs,?_⟩
  intro i
  rw [spongeFull_output fits ports valid i]
  exact outputs i

end RCSModel.XMSS.Production
