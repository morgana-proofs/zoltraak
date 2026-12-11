module

public import RCSModel.Recursive.ComponentsFoldRound
public import RCSModel.XMSS.SpongePermutation

/-! The quadratic-round gate equation at the actual PermCS ports. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production LeanVM.Parameters

noncomputable def messageField (m : Message bus) (start : Nat) (fits : start+1 < bus) : F128 :=
  word_to_F128 (m ⟨start,by omega⟩) + y * word_to_F128 (m ⟨start+1,fits⟩)

theorem fold_round_ports (fits : 52 ≤ bus) (p : AbstractPermCS.Ports (Message bus) 1 1)
    (valid : (foldRoundComponent.toConcrete bus).toAbstract.relation p) :
    messageField (p.receive 0) 13 (by omega) = messageField (p.send 0) 27 (by omega) ∧
    messageField (p.receive 0) 24 (by omega) =
      (Accumulator.TensorSemantics.roundPolynomial (messageField (p.receive 0) 11 (by omega))
        (messageField (p.send 0) 2 (by omega)) (messageField (p.send 0) 6 (by omega))).eval
        (messageField (p.receive 0) 13 (by omega)) := by
  obtain ⟨frame,_,holds,sent,received⟩ := frame_port_bindings foldRoundComponent p valid
  change Frame (64*48) at frame
  let w := readNative 0 (wordsOfFrame frame)
  have proj (m : Message bus) (description : Array PortWord)
      (bound : ∀ k : Fin bus, evalWord (description.getD k.val (.constant 0)) frame.toField = word_to_F128 (m k))
      (pos col : Nat) (live : pos+1 < bus)
      (lo : description.getD pos (.constant 0) = .witness col)
      (hi : description.getD (pos+1) (.constant 0) = .witness (col+1)) :
      messageField m pos live = fieldPair w col := by
    have a := bound ⟨pos,by omega⟩
    have b := bound ⟨pos+1,live⟩
    simp only [Fin.val_mk,lo,hi,witnessWord_nativeRead] at a b
    exact congrArg₂ (fun x z ↦ x+y*z) a.symm b.symm
  have inPort := proj _ foldRoundComponent.receives[0] (received (0 : Fin 1))
  have outPort := proj _ foldRoundComponent.sends[0] (sent (0 : Fin 1))
  have prescribed := inPort 13 11 (by omega) (by decide) (by decide)
  have challenge := outPort 27 17 (by omega) (by decide) (by decide)
  have prior := inPort 11 9 (by omega) (by decide) (by decide)
  have result := inPort 24 46 (by omega) (by decide) (by decide)
  have constant := outPort 2 13 (by omega) (by decide) (by decide)
  have quadratic := outPort 6 15 (by omega) (by decide) (by decide)
  obtain ⟨same,computed⟩ := fold_round_frame frame holds
  rw [prescribed,challenge,prior,result,constant,quadratic,same]
  exact ⟨rfl,computed⟩

end RCSModel.Recursive.Components
