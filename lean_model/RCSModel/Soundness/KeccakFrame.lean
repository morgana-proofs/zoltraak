module

public import RCSModel.Soundness.KeccakEndpoints
public import RCSModel.Soundness.KeccakPermutation

/-! Concrete semantics of the two twelve-round segments. A match at every
live output bit of both segments yields the exceptional PermCS call receipt. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakEndpoints

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr RCSModel.Standalone

def initialStates (s : Standalone.Layout) (words : Nat → UInt64) (id : Nat) : States :=
  fun half y ↦ sbit (state s words id y (if half = 0 then 1 else 0))

private theorem round_bits_congr {u v : Nat → Bool} (agree : ∀ j < 1600, u j = v j)
    (rc : UInt64) {wire : Nat} (valid : wire < 1600) : roundB rc u wire = roundB rc v wire := by
  have col (x z : Nat) (hx : x < 5) (hz : z < 64) : colB u x z = colB v x z := by
    simp only [colB,agree _ (by omega : 64*x+z<1600),agree _ (by omega : 64*(x+5)+z<1600),
      agree _ (by omega : 64*(x+10)+z<1600),agree _ (by omega : 64*(x+15)+z<1600),
      agree _ (by omega : 64*(x+20)+z<1600)]
  have lin (j : Nat) (_ : j < 1600) : Lb u j = Lb v j := by
    simp only [Lb,thetaB,agree _ (rhoPiSrc_lt (j := j)),
      col _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))]
  simp only [roundB,chiB,lin _ valid,lin _ (keccakAlong_lt 1 valid),lin _ (keccakAlong_lt 2 valid)]

/-- At real instances and real wires the bit-level GKR states are exactly the
corresponding lanes of the pinned Keccak rounds starting from committed data. -/
theorem stages_bit (s : Standalone.Layout) (words : Nat → UInt64) (id count y : Nat)
    (live : y < count) (half : Bool) (depth : Nat) (limit : depth ≤ 12) (wire : Nat) (inside : wire < 1600) :
    KeccakRewind.stages (initialStates s words id) count depth half.toNat y wire =
      sbit (roundsFrom (12*half.toNat) depth (state s words id y (region false half))) wire := by
  induction depth generalizing wire with
  | zero => cases half <;> simp [KeccakRewind.stages,live,initialStates,region,roundsFrom_zero]
  | succ d ih =>
    have hm : half.toNat ≤ 1 := by cases half <;> decide
    have roundBound : 12*half.toNat+d < 24 := by omega
    rw [KeccakRewind.stages,KeccakStates.after,ite_eq_left live,roundsFrom_succ roundBound,sbit_round _ _ inside,
      Nat.add_comm d (12*half.toNat)]
    exact round_bits_congr (fun j hj ↦ ih (by omega) j hj) _ inside

theorem state_ext {a b : KeccakState} (agree : ∀ j < 1600, sbit a j = sbit b j) : a = b := by
  apply Vector.ext
  intro i hi
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  simpa only [sbit_lane _ _ hz,lane_eq _ hi] using agree (64*i+z) (by omega)

theorem two_segments (a : KeccakState) : roundsFrom 12 12 (roundsFrom 0 12 a) = keccakF1600 a := by
  unfold roundsFrom keccakF1600
  rw [← List.foldl_append]
  rfl

def receipt {bus : Nat} (s : Standalone.Layout) (words : Nat → UInt64) (id y : Nat) :
    R1CSKeccakPermCS.Message bus :=
  Fin.rightpad bus 0 (Fin.cons 0 (Fin.cons id.toUInt64 (Fin.append
    (fun i : Fin 25 ↦ (state s words id y 1)[i.val])
    (fun i : Fin 25 ↦ (state s words id y 2)[i.val]))))

/-- A receipt recovered from the same candidate satisfies the exceptional component
if the two checked segment endpoints agree with the committed middle and output. -/
theorem receipt_of_matching_endpoints {bus : Nat} (fits : 52 ≤ bus) (s : Standalone.Layout)
    (words : Nat → UInt64) (id count y : Nat) (live : y < count)
    (agrees : ∀ (half : Bool) (wire : Nat), wire < 1600 →
      KeccakRewind.stages (initialStates s words id) count 12 half.toNat y wire =
        sbit (state s words id y (region true half)) wire) :
    (R1CSKeccakPermCS.keccakComponent id.toUInt64 fits).relation
      ⟨Fin.elim0,fun _ ↦ receipt s words id y⟩ := by
  have segment (half : Bool) : roundsFrom (12*half.toNat) 12 (state s words id y (region false half)) =
      state s words id y (region true half) := state_ext fun j hj ↦
    (stages_bit s words id count y live half 12 (by decide) j hj).symm.trans (agrees half j hj)
  have middle : roundsFrom 0 12 (state s words id y 1) = state s words id y 0 := segment false
  have output : roundsFrom 12 12 (state s words id y 0) = state s words id y 2 := segment true
  rw [← middle,two_segments] at output
  apply (KeccakPermutation.receipt_iff id.toUInt64 fits _).mpr
  refine ⟨state s words id y 1,?_⟩
  change receipt s words id y = _
  simp only [receipt,output]

/-- A false exceptional receipt forces the deployed endpoint opener and the
true twelfth-round state to disagree at a Boolean point of the sampled cube. -/
theorem invalid_receipt_has_disagreement {bus : Nat} (fits : 52 ≤ bus)
    {s : Standalone.Layout} (valid : s.valid = true) (words : Nat → UInt64)
    (id count y instBits : Nat) (live : y < count) (instanceInside : y < 2^instBits)
    (wireWidth : 13 ≤ s.key.inputBits) (instanceWidth : instBits ≤ s.header.instanceBits.toNat)
    (invalid : ¬ (R1CSKeccakPermCS.keccakComponent id.toUInt64 fits).relation
      ⟨Fin.elim0,fun _ ↦ receipt s words id y⟩) :
    ∃ (half : Bool) (wire : Nat), wire < 1600 ∧ Opening.endpointRead s words
      (statePoint s id (Accumulator.TensorSemantics.booleanPoint instBits y)
        (Accumulator.TensorSemantics.booleanPoint 11 wire) (bitE half) true) ≠
        bitE (KeccakRewind.stages (initialStates s words id) count 12 half.toNat y wire) := by
  by_contra! agree
  apply invalid
  apply receipt_of_matching_endpoints fits s words id count y live
  intro half wire hi
  have equal := agree half wire hi
  rw [read_at_cube s valid words id y instBits wire true half hi instanceInside wireWidth instanceWidth] at equal
  cases actual : KeccakRewind.stages (initialStates s words id) count 12 half.toNat y wire <;>
    cases expected : sbit (state s words id y (region true half)) wire <;> simp_all

end RCSModel.Soundness.KeccakEndpoints
end
