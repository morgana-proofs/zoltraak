module

public import RCSModel.Extraction.BitPortRows

/-! Both send and receive slots of every admitted ordinary component.
The layout check supplies the hypotheses for all three matrix representations;
short messages are evaluated with their actual zero-padded bus width. -/

@[expose] public section
namespace RCSModel.Extraction.PermCS.NativeAgreement

open RCSModel.R1CSKeccakPermCS

private theorem read_bits {n} (w : Fin n → UInt64) :
    readNative n w = bitValue w := by
  funext i
  by_cases low : i < 64*n
  · simp [readNative,low,bitValue]
  · have beyond : ¬i/64 < n := by omega
    have suffix : ¬n+i-64*n < n := by omega
    simp [readNative,low,suffix,bitValue,physicalBit,beyond]

private theorem read_words {n} (w : Fin n → UInt64) :
    readNative 0 w = wordValue w := by
  funext i
  simp [readNative,wordValue]

private def plain : PortWord → Bool
  | .affine _ => false
  | _ => true

private theorem word_port {n} (w : Fin n → UInt64) (word : PortWord) (simple : plain word = true)
    (layout : Layout) (native : layout.view = .word) (pureView : layout.booleanWords = none)
    (id channel row : Nat) :
    ((lowerPort id channel row layout word).map (sparseValue (wordValue w))).sum =
      (∑ c : Fin (64*n), word.linear c.val * (frameOfWords w).toField c) + word.affineConstant := by
  cases word with
  | constant v => simp [lowerPort,pureView,native,emit_eval,PortWord.linear,PortWord.affineConstant]
  | affine rows => cases simple
  | witness s =>
    simp only [lowerPort,pureView,native,emit_eval,Option.elim,one_mul,PortWord.linear,
      PortWord.affineConstant,add_zero]
    simpa only [one_mul,wordValue] using (nativeWord w s 1).symm

private theorem padded {port : Array PortWord} (p : PortWord → Bool)
    (all : port.all p = true) (zero : p (.constant 0) = true) (i : Nat) :
    p (port.getD i (.constant 0)) = true := by
  by_cases fits : i < port.size
  · simpa [Array.getD_eq_getD_getElem?,fits] using (Array.all_eq_true'.mp all) port[i] (Array.getElem_mem fits)
  · simp [Array.getD_eq_getD_getElem?,fits,zero]

/-- Each actual port word, including a padded zero word, contracts to exactly
the affine image of the shared physical frame. The only hypotheses are
checks already required by the production source/key certificate. -/
theorem port_row {cfg : ProgramConfig} (c : R1cs) (valid : c.WellFormed cfg)
    (layout : Layout) (same : layoutAgrees (.r1cs c) layout = true)
    (w : Fin c.witnessWords → UInt64) (port : Array PortWord) (belongs : port ∈ c.sends ++ c.receives)
    (i id channel row : Nat) :
    let word := port.getD i (.constant 0)
    ((lowerPort id channel row layout word).map (sparseValue (readNative c.bitWords w))).sum =
      (∑ col : Fin (64*c.witnessWords), word.linear col.val * (frameOfWords w).toField col) +
        word.affineConstant := by
  dsimp only
  cases view : layout.booleanWords with
  | some prefixWords =>
    have data : prefixWords = c.bitWords ∧ (c.sends ++ c.receives).all (fun p ↦ p.all (fun word ↦
        (projection word).bits.all fun (b,_) ↦ b < 64*prefixWords)) = true := by
      simp only [layoutAgrees,view,Bool.and_eq_true,beq_iff_eq] at same
      exact ⟨same.2.1.2,same.2.2⟩
    obtain ⟨rfl,h⟩ := data
    apply mixed_port _ _ _ _ _ _ _ view
    have prop := padded _ ((Array.all_eq_true'.mp h) _ belongs) (by rfl) i
    simpa only [List.all_eq_true,decide_eq_true_eq] using prop
  | none =>
    cases hv : layout.view with
    | bit =>
      have equal : c.bitWords = c.witnessWords := by
        simp only [layoutAgrees,view,hv,Bool.and_eq_true,beq_iff_eq] at same
        exact same.2.1
      rw [equal,read_bits]
      apply bit_port _ _ _ _ hv view
      have h := (Array.all_eq_true'.mp valid.2.2.2.2.2.2.2) _ belongs
      simp only [Bool.and_eq_true] at h
      exact padded _ h.2 (by simp [PortWord.valid]) i
    | word =>
      have data : c.bitWords = 0 ∧ (c.sends ++ c.receives).all (fun p ↦ p.all plain) = true := by
        simp only [layoutAgrees,view,hv,Bool.and_eq_true,beq_iff_eq] at same
        exact ⟨same.2.1.1,same.2.2⟩
      rw [data.1,read_words]
      exact word_port _ _ (padded plain ((Array.all_eq_true'.mp data.2) _ belongs) rfl i) _ hv view _ _ _

/-- The verifier-layout row is the actual send or receive matrix of the
source component, including every term, exact tuple word and affine column. -/
theorem port_matrix {cfg : ProgramConfig} (c : R1cs) (valid : c.WellFormed cfg)
    (layout : Layout) (same : layoutAgrees (.r1cs c) layout = true) (z : Frame (64*c.witnessWords))
    (receive : Bool) (id : Nat)
    (slot : Fin (if receive then c.receives else c.sends).size) (i : Fin cfg.bus_words) :
    let ports := if receive then c.receives else c.sends
    ((lowerPort id (if receive then 7 else 6) (slot.val*2^cfg.log_bus_words+i.val) layout
      (ports[slot].getD i.val (.constant 0))).map (sparseValue (readNative c.bitWords (wordsOfFrame z)))).sum =
      (portMatrix ports c.witnessWords cfg.bus_words).eval z.toField (slot,i) := by
  let ports := if receive then c.receives else c.sends
  have mem : ports[slot] ∈ c.sends ++ c.receives := by
    cases receive <;> simp [ports,Array.mem_append,Array.getElem_mem]
  simpa only [ports,frameOfWords_wordsOfFrame,portMatrix,AffineMatrix.eval,Matrix.mulVec,dotProduct,Pi.add_apply] using
    port_row c valid layout same (wordsOfFrame z) ports[slot] mem i.val id
      (if receive then 7 else 6) (slot.val*2^cfg.log_bus_words+i.val)

end RCSModel.Extraction.PermCS.NativeAgreement
