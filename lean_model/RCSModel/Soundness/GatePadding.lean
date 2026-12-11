module

public import RCSModel.Soundness.GateCube

/-! On the padded region, all eight ordinary channels vanish. This includes
the affine column and components whose visit count is zero. -/
@[expose] public section
namespace RCSModel.Soundness.GateCube

open LeanVM.Parameters LeanVM.Protocol.Verifier RCSModel.Standalone RCSModel.Accumulator.TensorSemantics
open ScheduledChannels MatrixAction Opening Tiling

theorem scalar_zero {s : Standalone.Layout} (valid : s.valid=true) (key : s.key.admissible=true)
    (w : Nat → UInt64) (y : Fin (2^s.header.instanceBits.toNat)) (z : Fin (2^s.key.componentBits))
    (c : Component) (look : s.key.components[z.val]? = some c) {j : Nat} (small : j<2^s.key.inputBits)
    (inactive : (s.statement.counts.getD z.val 0).toNat ≤ y.val) : scalar s w y z j=0 := by
  rw [scalar,localWord_eq,localBit_eq,readWitness_zero valid key _ _ _ _ _ c look small y.isLt z.isLt (Or.inr inactive),
    readWitness_zero valid key _ _ _ _ _ c look small y.isLt z.isLt (Or.inr inactive),add_zero]

theorem padded_channel (s : Standalone.Layout) (valid : s.valid=true) (key : s.key.admissible=true)
    (w : Nat → UInt64) (ch : Fin 8) (y : Fin (2^s.header.instanceBits.toNat))
    (z : Fin (2^s.key.componentBits)) (a t gamma : List E)
    (inactive : (s.statement.counts.getD z.val 0).toNat ≤ y.val) :
    channelValue s w (rows (booleanPoint s.header.instanceBits.toNat y) (booleanPoint s.key.componentBits z)
      a t gamma []) ch = 0 := by
  let g := rows (booleanPoint s.header.instanceBits.toNat y) (booleanPoint s.key.componentBits z) a t gamma []
  have each (e : Entry) (mem : e ∈ s.key.allEntries) : rowCoefficient s.key g e * entryRead s w g e = 0 := by
    by_cases selected : e.component=z.val
    · have real := (KeyShape.selector_layout_bounds s.key key e mem).1
      rw [selected] at real
      have look := List.getElem?_eq_getElem real
      rw [entry_at s valid key w y _ _ _ _ e (selected ▸ z.isLt)]
      cases col : e.column with
      | none => simp only [Option.elim_none,selected,ite_eq_right (Nat.not_lt.mpr inactive),mul_zero]
      | some j =>
        have inside := (KeyShape.admissible_entries s.key key e mem).2
        simp only [Entry.sourceIndex,col,Option.elim_some,pow_add,pow_one] at inside
        have small : j<2^s.key.inputBits := by omega
        simp [selected,scalar_zero valid key w y z _ look small inactive]
    · unfold rowCoefficient
      simp only [g,rows,kernel_at z,selected,ite_false,mul_zero,zero_mul]
  change (s.key.allEntries.map (fun e ↦ if e.channel=ch then rowCoefficient s.key g e * entryRead s w g e else 0)).sum=0
  have zero (e : Entry) (mem : e ∈ s.key.allEntries) :
      (if e.channel=ch then rowCoefficient s.key g e * entryRead s w g e else 0)=0 := by simp [each e mem]
  rw [List.map_congr_left zero]
  simp

end RCSModel.Soundness.GateCube
end
