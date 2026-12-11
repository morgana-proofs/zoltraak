module

public import RCSModel.Recursive.ComponentsFoldTerminal

/-! The fold terminal equation at the actual public OUTPUT and child cursor
ports. Both matrix values and all extension coordinates come from those ports. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production LeanVM.Parameters

def FoldPortPair (desc : Array PortWord) (atWord column : Nat) : Prop :=
  desc.getD atWord (.constant 0) = .witness column ∧ desc.getD (atWord+1) (.constant 0) = .witness (column+1)

instance (desc : Array PortWord) (atWord column : Nat) : Decidable (FoldPortPair desc atWord column) := by
  unfold FoldPortPair
  infer_instance

def FoldOutputPorts (r : R1cs) (s : 46 ≤ r.sends.size) (t : 2 ≤ r.receives.size) : Prop :=
  FoldPortPair r.sends[45] 24 680 ∧ FoldPortPair r.receives[1] 103 155 ∧
  FoldPortPair r.receives[1] 105 157 ∧ FoldPortPair r.receives[0] 92 91 ∧
  FoldPortPair r.receives[0] 138 137 ∧ ∀ i : Fin 21, FoldPortPair r.receives[0] (50+2*i.val) (49+2*i.val)

instance (r : R1cs) (s : 46 ≤ r.sends.size) (t : 2 ≤ r.receives.size) : Decidable (FoldOutputPorts r s t) := by
  unfold FoldOutputPorts
  infer_instance

def certifyFoldOutput (root : CertifiedFoldRoot source) :
    Except String (PLift (FoldOutputPorts root.root.component root.sends root.receives)) :=
  if checked : FoldOutputPorts root.root.component root.sends root.receives then .ok ⟨checked⟩
  else .error "recursive fold-terminal scalar ports changed"

theorem FoldPortPair.value {desc} {i column} (h : FoldPortPair desc i column) (hi : i+1 < bus)
    {words : Nat} (frame : Frame (64*words)) (m : Message bus)
    (link : ∀ j : Fin bus, evalWord (desc.getD j.val (.constant 0)) frame.toField = word_to_F128 (m j)) :
    messageField m i hi = fieldPair (readNative 0 (wordsOfFrame frame)) column := by
  have lo := link ⟨i,by omega⟩
  have hi' := link ⟨i+1,hi⟩
  simp only [Fin.val_mk,h.1,h.2,witnessWord_nativeRead] at lo hi'
  exact congrArg₂ (fun a b ↦ a + y*b) lo.symm hi'.symm

/-- The last actual round returns exactly the weighted tensor and
zero-extended Keccak evaluation in this root's OUTPUT receipt. -/
theorem fold_terminal_ports {r : R1cs} {s t} (rows : FoldTerminalRows r) (output : FoldOutputPorts r s t)
    (width : 140 ≤ bus) (p : AbstractPermCS.Ports (Message bus) r.sends.size r.receives.size)
    (valid : (r.toConcrete bus).toAbstract.relation p) :
    let cursor := p.receive ⟨1,by omega⟩
    let result := p.receive ⟨0,by omega⟩
    let extra := ∏ i : Fin 21, (1+messageField result (50+2*i.val) (by omega))
    messageField (p.send (foldRootSlot s (Fin.last 42))) 24 (by omega) =
      messageField cursor 103 (by omega) * messageField result 92 (by omega) +
      messageField cursor 105 (by omega) * messageField result 138 (by omega) * extra := by
  obtain ⟨frame,_,holds,sent,received⟩ := frame_port_bindings r p valid
  obtain ⟨round,wt,wk,vt,vk,extra⟩ := output
  let last := foldRootSlot s (Fin.last 42)
  let cursor : Fin r.receives.size := ⟨1,by omega⟩
  let result : Fin r.receives.size := ⟨0,by omega⟩
  have done := round.value (by omega) frame (p.send last) (sent last)
  have w₁ := wt.value (by omega) frame (p.receive cursor) (received cursor)
  have w₂ := wk.value (by omega) frame (p.receive cursor) (received cursor)
  have v₁ := vt.value (by omega) frame (p.receive result) (received result)
  have v₂ := vk.value (by omega) frame (p.receive result) (received result)
  have rest (i : Fin 21) := (extra i).value (by omega) frame (p.receive result) (received result)
  have padding : (∏ i : Fin 21, (1+messageField (p.receive result) (50+2*i.val) (by omega))) =
      ∏ i : Fin 21, (1+fieldPair (readNative 0 (wordsOfFrame frame)) (49+2*i.val)) :=
    Finset.prod_congr rfl (fun i _ ↦ congrArg (1+·) (rest i))
  dsimp only
  rw [done,w₁,w₂,v₁,v₂,padding]
  rw [← Finset.prod_range (fun i ↦ 1+fieldPair (readNative 0 (wordsOfFrame frame)) (49+2*i))]
  exact fold_terminal_frame rows frame holds

end RCSModel.Recursive.Components
