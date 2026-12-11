module

public import RCSModel.Soundness.KeccakCoupledBase

/-! The input factor of the last sumcheck. Only the low instance and wire
coordinates vary. The high instance bits and half selector are already fixed
by the χ round. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakInput

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open RCSModel.Standalone RCSModel.Accumulator TensorSemantics KeccakEndpoints Finset

def initial (s : Standalone.Layout) (w : Nat → UInt64) (id : Nat) : States :=
  KeccakRewind.stages (initialStates s w id) (s.statement.counts.getD id 0).toNat 0

def mixed (st : States) (h : E) (y j : Nat) : E :=
  (1+h)*bitE (st 0 y j)+h*bitE (st 1 y j)

def address (m y j : Nat) := y%2^m + 2^m*j

def read (m : Nat) (high : List E) (h : E) (st : States) (p : List E) : E :=
  ∑ y ∈ range (2^(m+high.length)), eqIndex high (y/2^m) *
    ∑ j ∈ range 1600, mixed st h y j * eqIndex p (address m y j)

noncomputable def affineRead (m : Nat) (high : List E) (h : E) (st : States) :
    CoordinateAffine (read m high h st) := by
  refine CoordinateAffine.finSum _ _ fun y ↦ ?_
  exact (CoordinateAffine.finSum _ _ fun j ↦
    (MatrixAction.affineIndex (address m y j)).scale (mixed st h y j)).scale _

theorem initial_bit (s : Standalone.Layout) (w : Nat → UInt64) (id y j : Nat) (b : Bool) (inside : j < 1600) :
    endpointBit s w id false b y j = bitE (initial s w id b.toNat y j) := by
  cases b <;> by_cases live : y < (s.statement.counts[id]?.getD 0).toNat <;>
    simp [endpointBit,initial,KeccakRewind.stages,initialStates,region,inside,live,bitE] <;>
    split <;> simp_all

theorem read_eq_endpoint {s : Standalone.Layout} (valid : s.valid = true) (keyOk : s.key.admissible = true)
    (w : Nat → UInt64) {id : Nat} {c : Component} (comp : s.key.components[id]? = some c)
    (keccak : c.keccak = true) (low high wire : List E) (h : E) (width : wire.length = 11)
    (keyWidth : 13 ≤ s.key.inputBits) (instWidth : low.length+high.length ≤ s.header.instanceBits.toNat)
    (idInside : id < 2^s.key.componentBits) :
    read low.length high h (initial s w id) (low++wire) =
      Opening.endpointRead s w (statePoint s id (low++high) wire h false) := by
  rw [read_as_lanes valid keyOk w comp keccak (low++high) wire h false width keyWidth
    (by simpa using instWidth) idInside]
  simp only [read,List.length_append]
  apply Finset.sum_congr rfl
  intro y _
  let term := fun a ↦ eqIndex wire a*((1+h)*endpointBit s w id false false y a + h*endpointBit s w id false true y a)
  have cut : ∑ a ∈ range 1600,term a = ∑ a ∈ range 2048,term a :=
    Finset.sum_subset (Finset.range_mono (by decide)) fun a _ outside ↦ by
      simp [term,endpointBit,mem_range.mpr.mt outside]
  change _ = eqIndex (low++high) y * ∑ a ∈ range 2048,term a
  rw [← cut]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have l := aligned_basis low wire (y%2^low.length) j (Nat.mod_lt _ (Nat.two_pow_pos _))
  have yEq : eqIndex (low++high) y = eqIndex low (y%2^low.length)*eqIndex high (y/2^low.length) := by
    simp only [eqIndex_eq_eqAt,eqAt_append]
    rw [← eqAt_mod low y]
  simp only [term,address,l,yEq,mixed,initial_bit _ _ _ _ _ _ (mem_range.mp hj),Bool.toNat_false,Bool.toNat_true]
  ring

end RCSModel.Soundness.KeccakInput
end
