module

public import RCSModel.Soundness.KeccakStates
public import LeanVM.Protocol.Verifier.EqKernel
public import LeanVM.ToMathlib.List

/-! The native lane/bit factoring of χ weights is the exact pinned Keccak
batch matrix. This bridges the native terminal and the donor's β transition. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakWeights

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open RCSModel.Standalone

theorem kernel_as_range (point : List E) :
    eqKernel point = (List.range (2^point.length)).map (eqAt point) := by
  apply List.ext_getElem
  · simp [eqKernel_length]
  · intro i hi hj
    have inside : i < 2^point.length := by simpa only [eqKernel_length] using hi
    have value := eqKernel_getD point i
    simp only [inside,ite_true,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
      Option.getD_some] at value
    simpa only [List.getElem_map,List.getElem_range] using value

def laneWeight (point : List E) (beta : E) (lane : Nat) : E :=
  let lanes := (eqKernel (point.drop 6)).toArray
  lanes.getD lane 0 + beta *
    (lanes.getD (keccakAlong (64*lane) 4 / 64) 0 + beta * lanes.getD (keccakAlong (64*lane) 3 / 64) 0)

def raw (point : List E) (beta : E) : List E :=
  (List.range 25).flatMap fun lane => (eqKernel (point.take 6)).map (laneWeight point beta lane * ·)

theorem raw_grid (point : List E) (beta : E) (width : point.length = 11) :
    raw point beta = (List.range 25).flatMap fun lane =>
      (List.range 64).map fun bit => laneWeight point beta lane * eqAt (point.take 6) bit := by
  have low : (point.take 6).length = 6 := by simp [width]
  simp only [raw,kernel_as_range,low,List.map_map]
  rfl

theorem raw_length (point : List E) (beta : E) (width : point.length = 11) :
    (raw point beta).length = 1600 := by rw [raw_grid point beta width,flatMap_length]

theorem raw_getD (point : List E) (beta : E) (width : point.length = 11) (wire : Nat) (inside : wire < 1600) :
    (raw point beta).getD wire 0 = laneWeight point beta (wire/64) * eqAt (point.take 6) (wire%64) := by
  rw [raw_grid point beta width]
  have mapped := flatMap_getD (fun lane bit => laneWeight point beta lane * eqAt (point.take 6) bit)
    64 25 (wire/64) (wire%64) (by omega) (Nat.mod_lt _ (by norm_num))
  have index : 64*(wire/64)+wire%64 = wire := by omega
  rw [index] at mapped
  exact mapped

theorem eqAt_split (point : List E) (wire : Nat) (width : point.length = 11) :
    eqAt point wire = eqAt (point.take 6) (wire%64) * eqAt (point.drop 6) (wire/64) := by
  have low : (point.take 6).length = 6 := by simp [width]
  conv_lhs => rw [← List.take_append_drop 6 point,eqAt_append,eqAt_mod (point.take 6)]
  simp only [low]
  rfl

theorem along_bit (wire shift : Nat) : keccakAlong wire shift % 64 = wire % 64 := by
  simp [keccakAlong,Nat.add_mod]

theorem along_lane (wire shift : Nat) :
    keccakAlong wire shift / 64 = keccakAlong (64*(wire/64)) shift / 64 := by
  simp only [keccakAlong,Nat.mul_div_cancel_left _ (by norm_num : 0 < 64),Nat.mul_mod_right]
  omega

theorem raw_eq_batchW (point : List E) (beta : E) (width : point.length = 11) :
    raw point beta = batchW point beta := by
  apply List.ext_getElem
  · simp [raw_length point beta width,batchW,keccakBits]
  · intro i hi hj
    have inside : i < 1600 := by simpa only [raw_length point beta width] using hi
    have left := raw_getD point beta width i inside
    have right := batchW_getD point width beta inside
    have lane (shift : Nat) :
        ((eqKernel (point.drop 6)).toArray).getD (keccakAlong (64*(i/64)) shift / 64) 0 =
          eqAt (point.drop 6) (keccakAlong i shift / 64) := by
      rw [List.getD_toArray,eqKernel_getD]
      have bounded := keccakAlong_lt shift inside
      have high : (point.drop 6).length = 5 := by simp [width]
      rw [← along_lane i shift,high,ite_eq_left (by omega)]
    have origin : ((eqKernel (point.drop 6)).toArray).getD (i/64) 0 = eqAt (point.drop 6) (i/64) := by
      rw [List.getD_toArray,eqKernel_getD]
      have high : (point.drop 6).length = 5 := by simp [width]
      rw [high,ite_eq_left (by omega)]
    rw [laneWeight,origin,lane 4,lane 3] at left
    rw [eqAt_split point i width,eqAt_split point (keccakAlong i 4) width,
      eqAt_split point (keccakAlong i 3) width,along_bit,along_bit] at right
    have equal : (raw point beta).getD i 0 = (batchW point beta).getD i 0 := by rw [left,right]; ring
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
      Option.getD_some] using equal

theorem weights_beta (claim : ChiClaim) (beta : E) (present : claim.beta = some beta)
    (width : claim.output.length = 11) : claim.weights = keccakLinearTranspose (batchW claim.output beta) := by
  unfold ChiClaim.weights
  simp only [present,Option.elim_some,Option.isSome_some,ite_true]
  change keccakLinearTranspose (raw claim.output beta) = _
  rw [raw_eq_batchW claim.output beta width]

theorem weights_length (claim : ChiClaim) (width : claim.output.length = 11) :
    claim.weights.length = 1600 := by
  cases present : claim.beta with
  | none =>
    have rawForm : claim.weights = raw claim.output 0 := by
      simp [ChiClaim.weights,present,raw,laneWeight]
    rw [rawForm,raw_length claim.output 0 width]
  | some beta => rw [weights_beta claim beta present width,keccakLinearTranspose_length]

end RCSModel.Soundness.KeccakWeights
end
