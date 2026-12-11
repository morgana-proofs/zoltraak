module

public import RCSModel.XMSS.LeafEndpointWords
public import RCSModel.XMSS.LeafAddress

/-! The 136 rate lanes actually consumed by the eight full sponge visits,
read directly through the formatter's extracted affine maps. -/

set_option maxRecDepth 8192
@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.AbstractPermCS RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

private theorem input_word : ∀ (k : Fin 4) (j : Fin 25),
    (formatter k).receives[(formatIn k).val].getD (2+j.val) (.constant 0) = .witness j.val := by decide

variable {source : CheckedProgram} {r : LeafExecution source} {entry first key digest}
  (s : WotsSequence r.cert r.trace r.width entry first key digest)

def WotsSequence.rateValue (t : LeafWord) : UInt64 :=
  evalLeafWord (fun b => entry ⟨3+b.val,by have := r.width; omega⟩)
    (addressLane (LeanXmss.hashDomainFields (.leaf key))) s.endpointWord t

theorem WotsSequence.rate_lane (a : Fin 8) (b : LeafBlockVisit r (s.visits a)) (i : Fin 17) :
    b.sponge.ports.receive (0 : Fin 2) ⟨5+i.val,by have := r.width; omega⟩ = s.rateValue (leafWord a i) := by
  have width := r.width
  let k := formatKind a
  let v := s.visits a
  let fm := wotsFormatter r.cert.lookups v.ports
  let pos : Fin source.data.config.bus_words := ⟨5+i.val,by omega⟩
  have src := formatter_rate_layout a i
  have matched := congrFun b.rateMsg pos
  have witness (j : Fin 25)
      (shape : (formatter k).sends[(formatOut k).val].getD pos.val (.constant 0) = .witness j.val) :
      b.sponge.ports.receive (0 : Fin 2) pos = fm ⟨2+j.val,by omega⟩ :=
    matched.trans ((sent_received_same (formatter k) b.writer.ports (b.writer.valid r.valid)
      (formatOut k) (formatIn k) pos ⟨2+j.val,by omega⟩ (shape.trans (input_word k j).symm)).trans
        (congrFun b.sourceMsg _))
  have constant (x : Nat)
      (shape : (formatter k).sends[(formatOut k).val].getD pos.val (.constant 0) = .constant x) :
      b.sponge.ports.receive (0 : Fin 2) pos = x.toUInt64 :=
    matched.trans (sent_constant (formatter k) b.writer.ports (b.writer.valid r.valid) (formatOut k) pos x shape)
  have validWord := formatter_carry_layout a i
  cases t : leafWord a i with
  | parameter half =>
    rw [t] at src
    have bound : 3+half.val<25 := by omega
    have raw := witness ⟨3+half.val,bound⟩ src
    have copied := (v.rule.parameters half).2.1
    have same : (⟨2+(3+half.val),by omega⟩ : Fin source.data.config.bus_words) = ⟨5+half.val,by omega⟩ := Fin.ext (show 2+(3+half.val)=5+half.val by omega)
    exact raw.trans ((congrArg fm same).trans (copied.trans (same_packed_word _ _ 3 (by omega) v.cursor.pp half)))
  | address =>
    rw [t] at src
    have value := (congrArg UInt64.toNat ((congrFun b.sourceMsg ⟨7,by omega⟩).trans v.rule.formatterState.2.1)).trans v.cursor.index
    exact matched.trans (formatter_leafAddress (by omega) k b.writer.ports (b.writer.valid r.valid) _ pos src key value)
  | endpoint chain half =>
    rw [t] at src validWord
    change blockFor chain=a ∨ (a.val%2=1 ∧ chain=carryChain a ∧ half=1) at validWord
    by_cases own : blockFor chain=a
    · simp only [formatWordSource,own,↓reduceIte] at src
      have raw := witness ⟨7+2*(laneFor chain).val+half.val,by omega⟩ src
      change _ = s.endpointWord chain half
      unfold WotsSequence.endpointWord
      rw [own]
      exact raw.trans (congrArg fm (Fin.ext (show 2+(7+2*(laneFor chain).val+half.val) = 9+2*(laneFor chain).val+half.val by omega)))
    · obtain ⟨odd,chainEq,halfEq⟩ := validWord.resolve_left own
      simp only [formatWordSource,own,↓reduceIte] at src
      have raw := witness 6 src
      change _ = s.endpointWord chain half
      rw [chainEq,halfEq]
      exact raw.trans (s.pending_high a odd)
  | zero => rw [t] at src; exact constant 0 src
  | delimiter => rw [t] at src; exact constant 1 src
  | last =>
    rw [t] at src
    exact (constant (2^63) src).trans (by decide : (2^63 : Nat).toUInt64=(2^63 : UInt64))

end RCSModel.XMSS.Production
end
