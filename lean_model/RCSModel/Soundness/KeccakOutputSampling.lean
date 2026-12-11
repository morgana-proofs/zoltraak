module

public import RCSModel.Soundness.KeccakEndpointQuery
public import RCSModel.Soundness.KeccakFrame
public import LeanVM.Protocol.Keccak.Gkr

/-! The first query samples instance bits, the segment bit and eleven wire
bits after one grind. A false receipt makes the resulting difference table
nonzero. Each fresh coordinate can hide that fact at one field value. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakOutput

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open RCSModel.Standalone RCSModel.Accumulator RCSModel.Accumulator.TensorSemantics KeccakEndpoints Finset
open scoped ENNReal

theorem escape {β : Type} (δ : β → Nat → E) (carry : β → Prop) (n : Nat)
    (acc : List E) (q : β) (bad : ¬ (ZeroOn (δ q) acc n ∧ carry q)) :
    avgE (fun c ↦ indE (ZeroOn (δ q) (acc++[c]) n ∧ carry q)) ≤ ztE n acc.length := by
  unfold ztE
  split_ifs with inside
  · by_cases keep : carry q
    · exact (avgE_mono fun _ ↦ indE_mono And.left).trans
        (zeroOn_escape (δ q) inside fun vanishes ↦ bad ⟨vanishes,keep⟩)
    · exact (avgE_mono fun _ ↦ indE_mono (q := False) fun h ↦ keep h.2).trans
        ((avgE_le_of_le fun _ ↦ (indE_of_not not_false).le).trans zero_le)
  · exact avgE_indE_le_one _

theorem total (L n : Nat) :
    (∑ i ∈ range n, (L:ENNReal)*ztE n (0+i)) = (L:ENNReal)*errE n := by
  calc
    _ = ∑ _i ∈ range n, (L:ENNReal)*errE 1 := sum_congr rfl fun i hi ↦ by
      simp [ztE,mem_range.mp hi]
    _ = _ := by simp [errE,nsmul_eq_mul,mul_assoc,mul_left_comm,mul_comm]

noncomputable def sampled {β : Type} [Finite β] {C : List Ev → Set β} {L : Nat} {ε T : ENNReal}
    (stable : Stable C) (size : ∀ h, (C h).ncard ≤ L) (δ : β → Nat → E) (carry : β → Prop)
    (n : Nat) (budget : (2:ENNReal)⁻¹ ^ grindingBits n * ((L:ENNReal)*errE n + T) ≤ ε) :
    Spec (query n) (Doomed C (fun q ↦ (∀ a < 2^n, δ q a = 0) ∧ carry q))
      (fun point hist ↦ point.length = n ∧
        Doomed C (fun q ↦ (∑ a ∈ range (2^n), eqAt point a * δ q a) = 0 ∧ carry q) hist)
      ε (if grindingBits n = 0 then (L:ENNReal)*errE n+T else 0) T := by
  let alive := fun (acc : List E) (q : β) ↦ ZeroOn (δ q) acc n ∧ carry q
  have draws := doomSampleN (εmax := ε) (T := T) stable size alive (ztE n) (escape δ carry n) n []
  simp only [List.length_nil,total,List.nil_append] at draws
  unfold Standalone.query
  refine ((doomGrind (T := (L:ENNReal)*errE n+T) stable (alive []) True _ budget).mono
    (fun _ pre ↦ ⟨trivial,Doomed.mono pre fun q h ↦ ⟨(zeroOn_nil (δ q) n).mp h.1,h.2⟩⟩)
    (fun _ _ h ↦ h.2) le_rfl le_rfl le_rfl).bind' fun _ ↦ ?_
  exact draws.mono (fun _ h ↦ h) (fun _ _ h ↦
    ⟨h.1,Doomed.mono h.2 fun q alive ↦ ⟨(zeroOn_full (δ q) h.1).mpr alive.1,alive.2⟩⟩)
    le_rfl le_rfl le_rfl

/-- Error at one unpadded coordinate before the first query. The two operands
come from the tiled output and the true rounds on the tiled input/midpoint. -/
def difference (s : Standalone.Layout) (words : Nat → UInt64) (id instBits addr : Nat) : E :=
  let y := addr % 2^instBits
  let seg := addr / 2^instBits % 2
  let a := addr / 2^instBits / 2
  let n := (s.statement.counts.getD id 0).toNat
  endpointBit s words id true (decide (seg = 1)) y a -
    (if a < 1600 then bitE (KeccakRewind.stages (initialStates s words id) n 12 seg y a) else 0)

theorem nonzero_of_invalid {bus : Nat} (fits : 52 ≤ bus) {s : Standalone.Layout}
    (valid : s.valid = true) (words : Nat → UInt64) (id y instBits : Nat)
    (live : y < (s.statement.counts.getD id 0).toNat) (inside : y < 2^instBits)
    (wireWidth : 13 ≤ s.key.inputBits) (instWidth : instBits ≤ s.header.instanceBits.toNat)
    (invalid : ¬ (R1CSKeccakPermCS.keccakComponent id.toUInt64 fits).relation
      ⟨Fin.elim0,fun _ ↦ receipt s words id y⟩) :
    ∃ j < 2^(instBits+12), difference s words id instBits j ≠ 0 := by
  obtain ⟨half,wire,hw,wrong⟩ :=
    invalid_receipt_has_disagreement fits valid words id _ y instBits live inside wireWidth instWidth invalid
  rw [read_at_cube s valid words id y instBits wire true half hw inside wireWidth instWidth] at wrong
  let p := 2^instBits
  let upper := half.toNat+2*wire
  have hp : 0 < p := Nat.two_pow_pos _
  have hm : half.toNat ≤ 1 := by cases half <;> decide
  have hu : upper+1 ≤ 2^12 := by dsimp [upper]; omega
  have div : (y+p*upper)/p = upper := by
    rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt inside,zero_add]
  have inP : y < p := inside
  have mod : (y+p*upper)%p = y := by simp [Nat.add_mod,Nat.mod_eq_of_lt inP]
  have tag : upper%2 = half.toNat := by dsimp [upper]; omega
  have high : upper/2 = wire := by dsimp [upper]; omega
  refine ⟨y+p*upper,?_,?_⟩
  · rw [pow_add]
    exact lt_of_lt_of_le (by rw [Nat.mul_succ]; omega : y+p*upper < p*(upper+1))
      (Nat.mul_le_mul_left p hu)
  · dsimp only [p] at div mod
    simp only [difference,p,div,mod,tag,high,endpointBit,hw,live,and_self,ite_true,sub_ne_zero]
    cases half <;> exact wrong

end RCSModel.Soundness.KeccakOutput
end
