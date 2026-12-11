module

public import RCSModel.Soundness.PackedRows
public import RCSModel.Soundness.ProductProjection
public import RCSModel.Standalone.Execution

/-! The actual RMFE opening message at the start of the gate verifier.
Groups run over every row, high instance and component in the key's padded
domain. Each group holds sixteen low instances in a single product. -/
@[expose] public section
namespace RCSModel.Soundness.PackedRows

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open RCSModel.Standalone RCSModel.Accumulator RCSModel.Accumulator.TensorSemantics
open RCSModel.Soundness.LowRounds Finset
open scoped ENNReal

abbrev Groups (s : Standalone.Layout) :=
  Fin (2^s.key.outputBits) × Fin (2^(s.header.instanceBits.toNat-4)) × Fin (2^s.key.componentBits)

def groupGate (s : Standalone.Layout) (i : Groups s) : GateResult :=
  let row := booleanPoint s.key.outputBits i.1.val
  ⟨0,booleanPoint (s.header.instanceBits.toNat-4) i.2.1.val,booleanPoint s.key.componentBits i.2.2.val,
    ⟨row,row,[],[],[]⟩,[]⟩

def groupWeight (s : Standalone.Layout) (q : LocalPoint) (i : Groups s) : E :=
  eqIndex q.a i.1.val * eqIndex (q.y.drop 4) i.2.1.val * eqIndex q.z i.2.2.val

def initialResidual (s : Standalone.Layout) (w : Nat → UInt64) (q : LocalPoint) : E :=
  ∑ i ∈ range 16, (eqKernel (q.y.take 4)).getD i 0 * ∑ r : Groups s, groupWeight s q r *
    (lane s w (groupGate s r) 3 i * lane s w (groupGate s r) 4 i + lane s w (groupGate s r) 5 i)

def initialValue (s : Standalone.Layout) (w : Nat → UInt64) (q : LocalPoint) (mu : List E) (kappa : E) : E :=
  ∑ r : Groups s, groupWeight s q r *
    (bitTotal s w (groupGate s r) mu 3 * bitTotal s w (groupGate s r) mu 4 + kappa * bitTotal s w (groupGate s r) mu 5)

theorem start_parser (q : LocalPoint) : packedStart q =
    (ProductProjection.program (fun coeff ↦ Standalone.projection (eqKernel (q.y.take 4)) coeff=0) >>= fun (xi,v) ↦
      let mu := keccakInstanceWeights xi
      pure (v,mu,sumE mu)) := by
  simp only [packedStart,ProductProjection.program,bind_assoc,pure_bind]

/-- Starting on a false Boolean zero check (or with a false carried condition),
the prover must retain a false initial shared-round value. The 47 coefficients
are fixed before the grind and the packing challenge. -/
noncomputable def startSpec {β : Type} [Finite β] {C : List Ev → Set β} (s : Standalone.Layout)
    (stable : Stable C) (size : ∀ h, (C h).ncard ≤ 1) (words : β → Nat → UInt64)
    (carry : β → Prop) (q : LocalPoint) (enough : 4 ≤ q.y.length) :
    Spec (packedStart q) (Doomed C (fun v ↦ initialResidual s (words v) q = 0 ∧ carry v))
      (fun out h ↦ out.2.1.length = 16 ∧ out.2.2 = sumE out.2.1 ∧
        Doomed C (fun v ↦ out.1 = initialValue s (words v) q out.2.1 out.2.2 ∧ carry v) h)
      εmsg 0 0 := by
  rw [start_parser]
  let check := fun coeff ↦ Standalone.projection (eqKernel (q.y.take 4)) coeff=0
  let G := groupGate s
  let weight := groupWeight s q
  let P := fun v ↦ aggregate univ weight G s (words v)
  have muWidth : (eqKernel (q.y.take 4)).length = 16 := by
    rw [eqKernel_length,List.length_take,Nat.min_eq_left enough]
    decide
  have agrees (v : β) (coeff : List E) (correct : ∀ i < 47, coeff.getD i 0 = (P v).coeff i)
      (accepted : check coeff) : initialResidual s (words v) q = 0 :=
    (projection univ weight G s (words v) _ coeff muWidth correct).symm.trans accepted
  have budget : (2 : ℝ≥0∞)⁻¹ ^ grindingBits (productBits-1) * ((1 : ℝ≥0∞) * errE 46) ≤ εmsg := by
    rw [one_mul,grindingBits_product]
    simpa only [errE,div_eq_mul_inv] using EndToEnd.Sound.discount_le 3 46 (by decide)
  refine (ProductProjection.specification stable size check _ carry P
    (fun v ↦ degree univ weight G s (words v)) agrees (by simpa only [Nat.cast_one] using budget)).bind' ?_
  rintro ⟨xi,v⟩
  refine (Spec.ret _).mono ?_ (fun _ _ h ↦ h) le_rfl le_rfl le_rfl
  intro h bad
  refine ⟨keccakInstanceWeights_length xi,rfl,bad.mono ?_⟩
  rintro candidate ⟨fits,kept⟩
  exact ⟨fits.trans (evaluate univ weight G s (words candidate) xi).symm,kept⟩

end RCSModel.Soundness.PackedRows
end
