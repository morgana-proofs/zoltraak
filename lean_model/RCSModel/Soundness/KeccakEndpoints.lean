module

public import RCSModel.Soundness.TiledTarget
public import RCSModel.Soundness.KeccakRewind
public import LeanVM.Protocol.EndToEnd.Front.LayoutArith

/-! The Keccak endpoint coordinates address the three states in the single tiled
frame. The first segment runs from input to midpoint and the second from midpoint
to output. All three lane vectors are recovered from the same candidate words. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakEndpoints

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr RCSModel.Standalone RCSModel.Extraction.PermCS
open RCSModel.Accumulator.TensorSemantics RCSModel.Soundness.Tiling

/-- State-block indices in units of 2048 bits. `ending` selects the input or
output of a segment, and `half` selects its round-constant schedule. -/
def region : Bool → Bool → Nat
  | false,false => 1
  | false,true => 0
  | true,false => 0
  | true,true => 2

private theorem selector_cube (id n : Nat) : selectorPoint id n = booleanPoint n id := by
  rw [EndToEnd.Front.selectorPoint_eq_boolPoint]
  induction n generalizing id with
  | zero => rfl
  | succ n ih => rw [Whir.Complete.boolPoint_succ,booleanPoint,ih]

private theorem zero_cube (n : Nat) : booleanPoint n 0 = List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [booleanPoint,ih,List.replicate_succ]

private theorem pad_cube {n width a : Nat} (fits : n ≤ width) (inside : a < 2^n) :
    booleanPoint n a ++ List.replicate (width-n) 0 = booleanPoint width a := by
  have split := booleanPoint_aligned n (width-n) a 0 inside
  simpa only [Nat.mul_zero,Nat.add_zero,Nat.add_sub_of_le fits,zero_cube] using split.symm

private theorem tag_cube (ending half : Bool) :
    (if ending then [0,bitE half] else [1 + bitE half,0]) = booleanPoint 2 (region ending half) := by
  cases ending <;> cases half <;> simp [region,booleanPoint,CharTwo.add_self_eq_zero]

/-- The deployed address constructor agrees with the literal integer address at
every Boolean point of the short instance/wire query, including either half. -/
theorem statePoint_cube (s : Standalone.Layout) (id y instBits wire : Nat) (ending half : Bool)
    (wireInside : wire < 2048) (instanceInside : y < 2^instBits)
    (wireWidth : 13 ≤ s.key.inputBits) (instanceWidth : instBits ≤ s.header.instanceBits.toNat) :
    statePoint s id (booleanPoint instBits y) (booleanPoint 11 wire) (bitE half) ending =
      cubeLocal s.key.inputBits s.header.instanceBits.toNat s.key.componentBits
        (wire+2048*region ending half) y id := by
  have regionBound : region ending half ≤ 2 := by cases ending <;> cases half <;> decide
  have joined : booleanPoint 11 wire ++ booleanPoint 2 (region ending half) =
      booleanPoint 13 (wire + 2048*region ending half) :=
    (booleanPoint_aligned 11 2 wire (region ending half) wireInside).symm
  have inside : wire + 2048*region ending half < 2^13 := by omega
  simp only [statePoint,cubeLocal,tag_cube,joined,booleanPoint_length,selector_cube,
    pad_cube wireWidth inside,pad_cube instanceWidth instanceInside]

def state (s : Standalone.Layout) (words : Nat → UInt64) (id y block : Nat) : KeccakState :=
  Vector.ofFn fun lane : Fin 25 ↦ packedBits fun bit : Fin 64 ↦
    decide (localBit s words y id (2048*block+(64*lane.val+bit.val)) ≠ 0)

theorem state_bit (s : Standalone.Layout) (words : Nat → UInt64) (id y block wire : Nat)
    (validWire : wire < 1600) :
    sbit (state s words id y block) wire = decide (localBit s words y id (wire+2048*block) ≠ 0) := by
  have lane : wire/64 < 25 := by omega
  have bit : wire%64 < 64 := Nat.mod_lt _ (by decide)
  rw [sbit_eq,lane_eq _ lane]
  simp only [state,Vector.getElem_ofFn]
  let bits := fun k : Fin 64 ↦ decide (localBit s words y id (2048*block+(64*(wire/64)+k.val)) ≠ 0)
  change (packedBits bits).toBitVec.getLsbD (wire%64) = _
  rw [show (packedBits bits).toBitVec.getLsbD (wire%64) = bits ⟨wire%64,bit⟩ from
    packedBits_getLsb bits ⟨wire%64,bit⟩]
  simp only [bits,show 2048*block+(64*(wire/64)+wire%64)=wire+2048*block by omega]

/-- The bit read by the actual tiling opener is the indicated bit of the
recovered 25-lane vector. This holds for arbitrary packed witness words. -/
theorem read_at_cube (s : Standalone.Layout) (valid : s.valid = true) (words : Nat → UInt64)
    (id y instBits wire : Nat) (ending half : Bool) (wireInside : wire < 1600)
    (instanceInside : y < 2^instBits) (wireWidth : 13 ≤ s.key.inputBits)
    (instanceWidth : instBits ≤ s.header.instanceBits.toNat) :
    Opening.endpointRead s words
      (statePoint s id (booleanPoint instBits y) (booleanPoint 11 wire) (bitE half) ending) =
      bitE (sbit (state s words id y (region ending half)) wire) := by
  rw [statePoint_cube s id y instBits wire ending half (by omega) instanceInside wireWidth instanceWidth,
    Opening.endpointRead_frame valid,state_bit _ _ _ _ _ _ wireInside,bitEmbedding_eval]
  by_cases h : localBit s words y id (wire+2048*region ending half) = 0 <;> simp [h]

end RCSModel.Soundness.KeccakEndpoints
end
