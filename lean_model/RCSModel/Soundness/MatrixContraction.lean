module

public import RCSModel.Soundness.ContractionWitness
public import RCSModel.Accumulator.FreshTensor

/-! Algebra and interactive certificate for the executable universal matrix sumcheck.
Its two prover scalars are the native matrix evaluator and the tiled virtual witness. -/

@[expose] public section
namespace RCSModel.Soundness.MatrixAction

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.Params
open RCSModel.Standalone RCSModel.Accumulator RCSModel.Accumulator.TensorSemantics
open RCSModel.Soundness.Opening
open scoped ENNReal

def claimAt (k : Key) (g : GateResult) (p : List E) (value : E) : TensorClaim :=
  ⟨k.programId,g.operands,p.take (1+k.inputBits),g.components,p.drop (1+k.inputBits),value⟩

/-- The native matrix decision at the sumcheck point, for arbitrary wire/component coordinates.
Its value is independent of the supplied value field in the deferred record. -/
def matrixAt (k : Key) (g : GateResult) (p : List E) : E := k.freshValue (claimAt k g p 0)

def rowCoefficient (k : Key) (g : GateResult) (e : Entry) : E :=
  let row :=
    if e.channel.val < 3 then (eqKernel g.operands.native).getD e.row 0
    else if e.channel.val < 6 then (eqKernel g.operands.boolean).getD e.row 0
    else g.operands.gamma.getD (e.row%2^(log2Ceil k.tupleWords)) 0 *
      (eqKernel g.operands.slot).getD (e.row/2^(log2Ceil k.tupleWords)) 0
  e.coefficient * row * (eqKernel g.components).getD e.component 0

def fixedCoefficient (k : Key) (g : GateResult) (e : Entry) : E :=
  rowCoefficient k g e * g.operands.scales.getD e.channel.val 0

def matrixEntry (k : Key) (g : GateResult) (e : Entry) (p : List E) : E :=
  fixedCoefficient k g e * (eqIndex (p.take (1+k.inputBits)) e.sourceIndex *
    (eqKernel (p.drop (1+k.inputBits))).getD e.component 0)

theorem matrixAt_terms (k : Key) (g : GateResult) (p : List E) :
    sumE (k.allEntries.map fun e ↦ matrixEntry k g e p) = matrixAt k g p := by
  unfold matrixAt Key.freshValue
  rw [foldl_add_map,zero_add,sumE,← List.sum_eq_foldl]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e _
  simp only [matrixEntry,fixedCoefficient,rowCoefficient,claimAt,List.getD_toArray,getD_zip_product]
  ring

noncomputable def matrixAtAffine (k : Key) (g : GateResult) : CoordinateAffine (matrixAt k g) :=
  (CoordinateAffine.listSum k.allEntries (matrixEntry k g) (fun e ↦
    ((affineIndex e.sourceIndex).concat (CoordinateAffine.kernelAt e.component) (1+k.inputBits)).scale
      (fixedCoefficient k g e))).congr (matrixAt_terms k g)

def contractionTerm (s : Standalone.Layout) (words : Nat → UInt64) (g : GateResult) (p : List E) : E :=
  matrixAt s.key g p * augmentedRead s words g.instances p

noncomputable def contractionSumSpec (s : Standalone.Layout) (words : Nat → UInt64) (g : GateResult) :
    let n := 1+s.key.inputBits+s.key.componentBits
    Spec (sumcheck g.target 3 (List.replicate n none))
      (fun _ ↦ g.target ≠ Cube.sum n (contractionTerm s words g))
      (fun res _ ↦ res.1.length = n ∧ res.2 ≠ contractionTerm s words g res.1) εmsg 0 0 :=
  (RomSpec.sumcheck_spec ((matrixAtAffine s.key g).product
    (augmentedReadAffine s words g.instances)).presentation _ _).mono
    (fun _ h ↦ h) (fun _ _ h ↦ h) err_two_le le_rfl le_rfl

def terminalPoint (s : Standalone.Layout) (g : GateResult) (p : List E) : LocalPoint :=
  ⟨(p.take (1+s.key.inputBits)).drop 1,g.instances,p.drop (1+s.key.inputBits)⟩

theorem augmented_terminal (s : Standalone.Layout) (words : Nat → UInt64) (g : GateResult) (p : List E) :
    let r := terminalPoint s g p
    let a := (p.take (1+s.key.inputBits)).headD 0
    augmentedRead s words g.instances p =
      (1+a)*ordinaryRead s words r + a*eqIndex r.a 0*s.support r.y r.z := by
  cases p <;> simp [augmentedRead,terminalPoint,contractionPoint,Nat.add_comm 1 s.key.inputBits]

/-- The last two scalar reads in the matrix argument create a prover-message boundary
before the endpoint challenges. `needed` permits a false preexisting endpoint to travel
through the contraction without charging it a second sumcheck. -/
noncomputable def contractSpec (s : Standalone.Layout) (W : Word) (words : Nat → UInt64) (g : GateResult)
    (needed : Prop) :
    let n := 1+s.key.inputBits+s.key.componentBits
    let root := rootShape s.stack s.statement.logInvRate.toNat W
    Spec (Standalone.contract s g)
      (fun h ↦ root h ∧ (needed → g.target ≠ Cube.sum n (contractionTerm s words g)))
      (fun (q,r,w) h ↦ root h ∧ (needed → s.key.freshValue q ≠ q.value ∨ w ≠ ordinaryRead s words r))
      εmsg 0 (1/(Fintype.card E : ℝ≥0∞)) := by
  classical
  let n := 1+s.key.inputBits+s.key.componentBits
  let f := contractionTerm s words g
  let root := rootShape s.stack s.statement.logInvRate.toNat W
  have sc : Spec (sumcheck g.target 3 (List.replicate n none))
      (fun _ ↦ needed → g.target ≠ Cube.sum n f)
      (fun v _ ↦ needed → v.2 ≠ f v.1) εmsg 0 0 := by
    by_cases yes : needed
    · exact (contractionSumSpec s words g).mono (fun _ pre ↦ pre yes) (fun _ _ post _ ↦ post.2)
        le_rfl le_rfl le_rfl
    · exact (returnsSpec _).mono (fun _ _ ↦ trivial) (fun _ _ _ h ↦ (yes h).elim)
        le_rfl le_rfl le_rfl
  have saved := EndToEnd.Sound.Spec.frame sc root
    (keep_commits (moves_sumcheck (by decide : 3 ≤ 2^67) _ _)
      (fun cs ↦ ShapeOK₀ s.stack s.statement.logInvRate.toNat cs ∧ wordOf cs 0 = W))
  unfold Standalone.contract
  refine (saved.mono (fun _ h ↦ ⟨h.2,h.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' ?_
  rintro ⟨p,v⟩
  let P := fun h ↦ (needed → v ≠ f p) ∧ root h
  have keep : ∀ h x, P h → P (h++[Ev.read x]) := fun _ x h ↦ ⟨h.1,rootShape_read h.2 x⟩
  have matrix : Spec VerifierProgram.readScalar P (fun _ ↦ P) εmsg 0 0 := Spec.readE keep zero_le
  let T := 1/(Fintype.card E : ℝ≥0∞)
  have tiny : T ≤ εmsg := by
    simpa only [T,pow_zero,Nat.cast_one,one_mul,div_eq_mul_inv] using discount_le 0 1 (by decide)
  have witness : Spec VerifierProgram.readScalar P (fun _ ↦ P) εmsg 0 T := Spec.readE keep tiny
  refine matrix.bind' fun m ↦ witness.bind' fun w ↦ ?_
  let r := terminalPoint s g p
  let a := (p.take (1+s.key.inputBits)).headD 0
  let expected := (1+a)*w + a*eqIndex r.a 0*s.support r.y r.z
  let q := claimAt s.key g p m
  let post := fun (_ : Unit) h ↦ root h ∧ (needed → s.key.freshValue q ≠ q.value ∨ w ≠ ordinaryRead s words r)
  have checked : Spec (VerifierProgram.require (v = m*expected)) P post εmsg T T := by
    refine Spec.require ?_
    intro h hp ok
    refine ⟨hp.2,?_⟩
    intro need
    by_contra! both
    apply hp.1 need
    have same : matrixAt s.key g p = m := both.1
    change v = matrixAt s.key g p * augmentedRead s words g.instances p
    rw [same,augmented_terminal]
    simpa only [expected,both.2] using ok
  exact checked.bind' fun _ ↦ Spec.ret (Post := fun (q,r,w) h ↦ root h ∧
    (needed → s.key.freshValue q ≠ q.value ∨ w ≠ ordinaryRead s words r)) (claimAt s.key g p m,r,w)

end RCSModel.Soundness.MatrixAction
end
