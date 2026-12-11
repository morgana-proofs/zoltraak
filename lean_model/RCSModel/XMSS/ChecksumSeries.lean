module

public import RCSModel.XMSS.SliceOps

/-! A reusable nine-digit checksum reduction from checked source carry rows. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

structure ChecksumSeries (component : R1cs) : Type where
  words : component.witnessWords = 55
  slices : ∀ i : Fin 9, AddSlice component 8
    (wordBitForm (checksumPrevious i) 8) (wordBitForm (576+2*i.val) 2)
    (wordBitForm (1792+8*i.val) 8)

def checkChecksumSeries (component : R1cs) : Except String (ChecksumSeries component) := do
  if words : component.witnessWords = 55 then
    let checks := fun i : Fin 9 => checkAddSlice component (checksumOffset i) 8
      (wordBitForm (checksumPrevious i) 8) (wordBitForm (576+2*i.val) 2) (wordBitForm (1792+8*i.val) 8)
    if good : ∀ i : Fin 9, (checks i).isOk then
      let all := fun i => (checks i).toOption.get (by
        have checked := good i
        cases result : checks i <;> simp_all [Except.isOk,Except.toBool,Except.toOption])
      return ⟨words,all⟩
    else throw "WOTS checksum carry rows changed"
  else throw "WOTS checksum frame dimensions changed"

/-- Unlike the lower-level row theorem, this needs no operand interpretation hypotheses. -/
theorem ChecksumSeries.word {component : R1cs}
    (certificate : ChecksumSeries component) (ordinal : Fin 9)
    (frame : Frame (64*component.witnessWords))
    (holds : (component.toConcrete bus).boolean.Holds frame) :
    (sliceWord frame (checksumPrevious ordinal) 8).toNat +
      (sliceWord frame (576+2*ordinal.val) 2).toNat =
      (sliceWord frame (1792+8*ordinal.val) 8).toNat := by
  have previousFits : checksumPrevious ordinal+8 ≤ 64*component.witnessWords := by
    rw [certificate.words]
    unfold checksumPrevious
    split_ifs <;> have hi := ordinal.isLt <;> omega
  have digitFits : 576+2*ordinal.val+2 ≤ 64*component.witnessWords := by
    rw [certificate.words]
    have hi := ordinal.isLt
    omega
  have nextFits : 1792+8*ordinal.val+8 ≤ 64*component.witnessWords := by
    rw [certificate.words]
    have hi := ordinal.isLt
    omega
  refine addRows_sum (by decide) _ _ _ frame ?_ ?_ ?_ ((certificate.slices ordinal).equations frame holds) ?_ ?_ ?_
  · intro i _
    exact wordBitForm_sliceWord_extended frame _ 8 (by decide) previousFits i
  · intro i _
    exact wordBitForm_sliceWord_extended frame _ 2 (by decide) digitFits i
  · intro i _
    exact wordBitForm_sliceWord_extended frame _ 8 (by decide) nextFits i
  · exact sliceWord_bound frame _ 8 (by decide)
  · have bound := sliceWord_bound frame (576+2*ordinal.val) 2 (by decide)
    omega
  · exact sliceWord_bound frame _ 8 (by decide)

/-- All nine bounded adders telescope to the actual input/output checksum bytes.
Later block-dispatch reasoning determines which of these nine digits are active. -/
theorem ChecksumSeries.block {component : R1cs}
    (certificate : ChecksumSeries component)
    (frame : Frame (64*component.witnessWords))
    (holds : (component.toConcrete bus).boolean.Holds frame) :
    (sliceWord frame 384 8).toNat +
      (∑ i ∈ Finset.range 9, (sliceWord frame (576+2*i) 2).toNat) =
      (sliceWord frame 1856 8).toNat := by
  let checksumAt (n : Nat) := if n = 0 then (sliceWord frame 384 8).toNat
    else (sliceWord frame (1784+8*n) 8).toNat
  have telescopes (n : Nat) (bound : n ≤ 9) :
      (sliceWord frame 384 8).toNat +
        (∑ i ∈ Finset.range n, (sliceWord frame (576+2*i) 2).toNat) = checksumAt n := by
    induction n with
    | zero => simp [checksumAt]
    | succ n ih =>
      have step := certificate.word (⟨n,by omega⟩ : Fin 9) frame holds
      change (sliceWord frame (if n=0 then 384 else 1784+8*n) 8).toNat +
        (sliceWord frame (576+2*n) 2).toNat = (sliceWord frame (1792+8*n) 8).toNat at step
      have previous : (sliceWord frame (if n=0 then 384 else 1784+8*n) 8).toNat = checksumAt n := by
        by_cases zero : n=0 <;> simp [zero,checksumAt]
      rw [previous] at step
      rw [Finset.sum_range_succ,← Nat.add_assoc,ih (by omega),step]
      simp [checksumAt,show 1784+8*(n+1)=1792+8*n by omega]
  simpa [checksumAt] using telescopes 9 (by decide)

end RCSModel.XMSS.Production
