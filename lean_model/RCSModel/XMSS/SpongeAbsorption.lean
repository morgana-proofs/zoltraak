module

public import RCSModel.XMSS.SpongePermutation
public import RCSModel.XMSS.AffineWordPorts

/-! The state bus and rate input are bound to the full sponge's permutation input. -/

set_option maxRecDepth 8192
@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

private theorem xor_evaluation {words} (frame : Frame (64*words)) (left right : Fin words) :
    evalWord (xorWords left.val right.val) frame.toField =
      evalWord (.witness left.val) frame.toField + evalWord (.witness right.val) frame.toField := by
  rw [xor_word_port_evaluation,witness_port_evaluation,witness_port_evaluation,word_xor]

/-- Every rate lane is XORed with the matching authenticated previous-state lane. -/
theorem spongeFull_absorption (width : 28 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 2)
    (valid : (spongeFull.toConcrete bus).toAbstract.relation ports) (i : Fin 17) :
    ports.send 0 ⟨2+i.val,by omega⟩ =
      ports.receive 0 ⟨5+i.val,by omega⟩ ^^^ ports.receive 1 ⟨3+i.val,by omega⟩ := by
  obtain ⟨frame,sent,received⟩ := boolean_port_bindings spongeFull ports valid
  have bound := i.isLt
  have emit := sent (0 : Fin 2) ⟨2+i.val,by omega⟩
  have payload := received (0 : Fin 2) ⟨5+i.val,by omega⟩
  have state := received (1 : Fin 2) ⟨3+i.val,by omega⟩
  have emitShape : (spongeFull.sends[0]).getD (2+i.val) (.constant 0) =
      xorWords (3+i.val) (20+i.val) := by
    simp (disch := omega) [spongeFull,Array.getD,Array.getElem_append,Array.getElem_ofFn,fullLane,
      show 2+i.val-2=i.val by omega,show 2+i.val<52 by omega,
      show ¬2+i.val≤1 by omega,show i.val<25 by omega,show i.val<17 by omega]
  have payloadShape : (spongeFull.receives[0]).getD (5+i.val) (.constant 0) =
      .witness (3+i.val) := by
    simp (disch := omega) [spongeFull,Array.getD,Array.getElem_append,Array.getElem_ofFn,
      show 5+i.val-2=3+i.val by omega,show 5+i.val<22 by omega,show ¬5+i.val≤1 by omega]
  have stateShape : (spongeFull.receives[1]).getD (3+i.val) (.constant 0) =
      .witness (20+i.val) := by
    simp (disch := omega) [spongeFull,Array.getD,Array.getElem_append,Array.getElem_ofFn,
      show 3+i.val-3=i.val by omega,show 3+i.val<28 by omega]
  simp only [Fin.val_zero,Fin.val_one] at emit payload state
  rw [emitShape] at emit
  rw [payloadShape] at payload
  rw [stateShape] at state
  apply word_to_F128_injective
  rw [← emit,xor_evaluation (words := spongeFull.witnessWords) frame
      ⟨3+i.val,by change 3+i.val<70; omega⟩ ⟨20+i.val,by change 20+i.val<70; omega⟩,
    payload,state,word_xor]

/-- The capacity lanes are carried over unchanged before applying the permutation. -/
theorem spongeFull_capacity (width : 28 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 2)
    (valid : (spongeFull.toConcrete bus).toAbstract.relation ports) (i : Fin 8) :
    ports.send 0 ⟨19+i.val,by omega⟩ = ports.receive 1 ⟨20+i.val,by omega⟩ := by
  apply sent_received_same spongeFull ports valid (0 : Fin 2) (1 : Fin 2)
  have bound := i.isLt
  simp (disch := omega) [spongeFull,Array.getD,Array.getElem_append,Array.getElem_ofFn,fullLane,
    show 19+i.val-2=17+i.val by omega,show 20+i.val-3=17+i.val by omega,
    show 19+i.val<52 by omega,show ¬19+i.val≤1 by omega,show 17+i.val<25 by omega,
    show ¬17+i.val<17 by omega,show 20+i.val<28 by omega,show ¬20+i.val<3 by omega]

end RCSModel.XMSS.Production
