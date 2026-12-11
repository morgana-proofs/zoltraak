module

public import RCSModel.Soundness.TiledTarget
public import LeanVM.Protocol.EndToEnd.Front.BusSpec
import LeanVM.Protocol.EndToEnd.Sound.Moves

/-! From the batched virtual claim to an opening of the unique OOD candidate, using the
actual order of the sumcheck, scalar reads, slice reads, ring switch and WHIR. -/

@[expose] public section
namespace RCSModel.Soundness.Opening

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.Params
open RCSModel.Accumulator
open scoped ENNReal

def rootShape (μ rate : Nat) (W : Word) (h : List Ev) : Prop :=
  ShapeOK₀ μ rate (commits h) ∧ wordOf (commits h) 0 = W

theorem rootShape_read {μ rate W h} (shape : rootShape μ rate W h) (x : E) :
    rootShape μ rate W (h ++ [Ev.read x]) := by simpa [rootShape,commits_append_hist,commits] using shape

/-- Candidate identity refers to the root read before the OOD point. WHIR's subsequent
commitments leave that first root at the same index. -/
noncomputable def pinnedRingSpec {μ rate : Nat} (adm : Whir.Admissible μ rate) (W : Word)
    (pt : List E) (fit : pt.length ≤ μ) (sv : Fin 64 → E) (ood : StackClaim) (multi : IsMultiaffine μ ood.1) :
    Spec (Standalone.ringAndWhir μ rate pt (List.ofFn sv) ood) (rootShape μ rate W)
      (fun _ _ ↦ ∃ q ∈ answering μ rate W ood, packedSlice q pt = sv) εmsg 0 0 := by
  have S := ringAndWhirSpec adm W pt fit sv ood multi
  refine (EndToEnd.Sound.Spec.frame S (fun h ↦ firstWord h = some W)
    (fun _ l _ first ↦ firstWord_append first l)).mono ?_ ?_ le_rfl le_rfl le_rfl
  · intro h shape
    exact ⟨shape, (shape_word shape.1).trans (congrArg some shape.2)⟩
  · rintro _ h ⟨⟨q,hq,ok⟩,first⟩
    have hw : wordOf (commits h) 0 = W := by
      change firstWordC (commits h) = some W at first
      cases cs : commits h with
      | nil => simp [cs,firstWordC] at first
      | cons hd tl =>
        simpa [firstWordC,wordOf,cs] using first
    rw [hw] at hq
    exact ⟨q,⟨hq,ok.2⟩,ok.1⟩

theorem err_two_le : KeccakGkr.errE 2 ≤ εmsg := by
  simpa only [pow_zero,one_mul,KeccakGkr.errE,div_eq_mul_inv] using
    discount_le 0 2 (by decide)

theorem samples_of_length (xs : List E) (n : Nat) (length : xs.length = n) :
    List.ofFn (fun i : Fin n ↦ xs.getD i 0) = xs := by
  apply List.ext_getElem (by simpa using length.symm)
  intro i _ hi
  rw [List.getElem_ofFn]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]

/-- A structural fact about all instruction paths transfers to the interactive compiler
with zero escape probability, for any program and any transcript. -/
def returnsSpec {α : Type} (p : VerifierProgram α) :
    Spec p (fun _ ↦ True) (fun a _ ↦ VerifierProgramLogic.PossibleReturn p a) εmsg 0 0 where
  D _ _ := True
  V _ _ := 0
  le_one _ _ := zero_le_one
  start_D _ _ := trivial
  start_V _ _ := le_rfl
  read := by intros; trivial
  grind := by intros; trivial
  commit := by intros; trivial
  sample := by intros; simp
  query := by intros; rfl
  moveEnd := by intros; contradiction
  retEnd := by intros; contradiction
  retDoom := by intros; simp
  post := by intro _ l a _ ha _; exact possible_after_ret p l a ha
  bound := by intros; simp

/-- An incorrect weighted tiling target for the previously selected column cannot reach a
successful WHIR return in the specification's good transcript. -/
noncomputable def weightedSpec {s : Standalone.Layout} (valid : s.valid = true) (W : Word)
    (r : Standalone.LocalPoint) (value : E) (extra : List WeightedEndpoint) (ood : StackClaim)
    (multi : IsMultiaffine s.stack ood.1) (q : Column s.stack)
    (sole : ∀ q' ∈ answering s.stack s.statement.logInvRate.toNat W ood, q' = q) :
    let n := s.header.wordBits.toNat + 6
    Spec (Standalone.openWeighted s r value extra ood)
      (fun h ↦ rootShape s.stack s.statement.logInvRate.toNat W h ∧
        ((answering s.stack s.statement.logInvRate.toNat W ood).Nonempty →
          target value extra ≠ Cube.sum n (summand s r extra (candidateWords q))))
      (fun _ _ ↦ False) εmsg 0 0 := by
  let n := s.header.wordBits.toNat+6
  let rate := s.statement.logInvRate.toNat
  let root := rootShape s.stack rate W
  let cube := summand s r extra (candidateWords q)
  let live := (answering s.stack rate W ood).Nonempty
  have sc : Spec (sumcheck (target value extra) 3 (List.replicate n none))
      (fun _ ↦ live → target value extra ≠ Cube.sum n cube)
      (fun res _ ↦ res.1.length = n ∧ (live → res.2 ≠ cube res.1)) εmsg 0 0 := by
    by_cases present : live
    · exact (tiledSumcheckSpec s r value extra (candidateWords q)).mono
        (fun _ h ↦ h present) (fun _ _ h ↦ ⟨h.1, fun _ ↦ h.2⟩) err_two_le le_rfl le_rfl
    · exact (returnsSpec _).mono (fun _ _ ↦ trivial)
        (fun res _ possible ↦ ⟨by simpa using Accumulator.sumcheck_possible_length _ _ _ _ _ possible,
          fun h ↦ (present h).elim⟩) le_rfl le_rfl le_rfl
  have framed := EndToEnd.Sound.Spec.frame sc root
    (keep_commits (moves_sumcheck (by decide : 3 ≤ 2^67) _ _)
      (fun cs ↦ ShapeOK₀ s.stack rate cs ∧ wordOf cs 0 = W))
  unfold Standalone.openWeighted
  refine (framed.mono (fun _ pre ↦ ⟨pre.2,pre.1⟩) (fun _ _ post ↦ post)
    le_rfl le_rfl le_rfl).bind' ?_
  rintro ⟨p,res⟩
  let P := fun h ↦ (p.length = n ∧ (live → res ≠ cube p)) ∧ root h
  have stable : ∀ h x, P h → P (h++[Ev.read x]) := fun _ x hp ↦ ⟨hp.1,rootShape_read hp.2 x⟩
  have read : Spec VerifierProgram.readScalar P (fun _ ↦ P) εmsg 0 0 := Spec.readE stable zero_le
  refine read.bind' fun w ↦ ?_
  let check := res = weight s r extra p * w
  let P' := fun h ↦ P h ∧ check
  have guard : Spec (VerifierProgram.require check) P (fun _ ↦ P') εmsg 0 0 :=
    Spec.require fun _ h yes ↦ ⟨h,yes⟩
  refine guard.bind' fun _ ↦ (readNSpec P' (fun h x hp ↦ ⟨stable h x hp.1,hp.2⟩) zero_le 64).bind' ?_
  intro slices
  let fit := (p.drop 6).length ≤ s.stack
  let sv := fun i : Fin 64 ↦ slices.getD i 0
  let contrad := ¬ ∃ q' ∈ answering s.stack rate W ood, packedSlice q' (p.drop 6) = sv
  let post := fun (_ : Unit) h ↦ root h ∧ fit ∧ slices.length = 64 ∧ contrad
  have sliceGuard : Spec (VerifierProgram.require (dot (eqKernel (p.take 6)) slices = w))
      (fun h ↦ slices.length = 64 ∧ P' h) post εmsg 0 0 := by
    refine Spec.require ?_
    rintro h ⟨hs,⟨⟨hp,wrong⟩,rootOk⟩,good⟩ dotOk
    have len : (p.drop 6).length = s.header.wordBits.toNat := by simp [hp,n]
    have low : (p.take 6).length = 6 := by simp [hp,n]
    refine ⟨rootOk,by simpa only [fit,len,Standalone.Layout.stack] using (le_max_right 16 s.header.wordBits.toNat),hs,?_⟩
    rintro ⟨u,hu,agree⟩
    have liveNow : live := ⟨u,hu⟩
    obtain rfl := sole u hu
    have listEq := (congrArg List.ofFn agree).trans (samples_of_length _ _ hs)
    rw [← listEq,slice_interpolation _ _ _ low] at dotOk
    apply wrong liveNow
    simpa only [cube,summand,witnessPolynomial,denseEvaluation,len,List.take_append_drop] using
      good.trans (congrArg (weight s r extra p * ·) dotOk.symm)
  refine sliceGuard.bind' fun _ ↦ ?_
  by_cases usable : fit ∧ slices.length = 64
  · have tail := (pinnedRingSpec (admissible valid) W _ usable.1 sv ood multi).congr
      (p' := Standalone.ringAndWhir s.stack rate (p.drop 6) slices ood) (by rw [samples_of_length slices 64 usable.2])
    exact (EndToEnd.Sound.Spec.frame tail (fun _ ↦ contrad) (fun _ _ _ no ↦ no)).mono
      (fun _ h ↦ ⟨h.1,h.2.2.2⟩) (fun _ _ h ↦ h.2 h.1) le_rfl le_rfl le_rfl
  · exact Compile.Spec.dead.mono (fun _ h ↦ usable ⟨h.2.1,h.2.2.1⟩)
      (fun _ _ h ↦ h) le_rfl le_rfl le_rfl

end RCSModel.Soundness.Opening
end
