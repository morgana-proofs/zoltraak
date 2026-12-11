module

public import RCSModel.Soundness.Execution
public import RCSModel.Soundness.SharedRound
public import RCSModel.Accumulator.Correctness

/-! The final tiled sumcheck, slice check and commitment opening on an accepting execution path. -/

@[expose] public section
namespace RCSModel.Soundness.Opening

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier RCSModel.VerifierProgramLogic
open RCSModel.Standalone (LocalPoint)
open RCSModel.Accumulator (eqIndex)

def paddedClaim (words : List E) (target : E) (weight : List E → E) : StackClaim :=
  (fun x ↦ weight (x.take words.length) * eqIndex (x.drop words.length) 0, target)

abbrev WeightedEndpoint := LocalPoint × E × E

def endpointSamples (ends : List (LocalPoint × E)) : VerifierProgram (List WeightedEndpoint) :=
  ends.mapM fun (p,v) ↦ do return (p,v,← VerifierProgram.sampleChallenge)

def target (value : E) (extra : List WeightedEndpoint) : E :=
  value + sumE (extra.map fun (_,v,w) ↦ v*w)

def weight (s : Standalone.Layout) (r : LocalPoint) (extra : List WeightedEndpoint) (p : List E) : E :=
  indexMle (p.take 6) * s.initial .word r (p.drop 6) + s.initial .bit r p +
    sumE (extra.map fun (q,_,w) ↦ w * s.initial .bit q p)

theorem endpoint_origins {ends : List (LocalPoint × E)} {extra : List WeightedEndpoint}
    (h : PossibleReturn (endpointSamples ends) extra) :
    extra.map (fun (p,v,_) ↦ (p,v)) = ends := by
  induction ends generalizing extra with
  | nil =>
    have e := (possible_ret_iff _ _).mp h
    subst extra
    rfl
  | cons head tail ih =>
    rcases head with ⟨p,v⟩
    change PossibleReturn (List.mapM _ ((p,v)::tail)) extra at h
    rw [List.mapM_cons] at h
    obtain ⟨a,ha,rest⟩ := (possible_bind_iff ..).mp h
    obtain ⟨w,_,hval⟩ := (possible_bind_iff ..).mp ha
    have ea := (possible_ret_iff _ _).mp hval
    subst a
    obtain ⟨xs,hxs,he⟩ := (possible_bind_iff ..).mp rest
    have e := (possible_ret_iff _ _).mp he
    subst extra
    exact congrArg ((p,v) :: ·) (ih hxs)

/-- The sixteen map challenges occur after all sixty-four slice values have been read. -/
def mapResult (words slices draws : List E) : E × (List E → E) :=
  let f := draws.take ringMapWidth
  let g := draws.drop ringMapWidth
  (ringTarget slices f g, fun x ↦ ringWeight words x (ringCoefficients f g))

theorem ring_draws {words slices : List E} {result : E × (List E → E)}
    (h : PossibleReturn (ringSwitch words slices) result) :
    ∃ draws : List E, draws.length = 16 ∧ result = mapResult words slices draws := by
  unfold ringSwitch at h
  obtain ⟨_,_,h⟩ := (possible_bind_iff ..).mp h
  obtain ⟨draws,hd,last⟩ := (possible_bind_iff ..).mp h
  exact ⟨draws, Accumulator.samples_possible_length _ _ hd,
    ((possible_ret_iff _ _).mp last).symm⟩

theorem ood_point {n : Nat} {ood : StackClaim} (h : PossibleReturn (readOod n) ood) :
    ∃ z : List E, z.length = n ∧ ood.1 = eqEval z := by
  unfold readOod at h
  obtain ⟨_,_,h⟩ := (possible_bind_iff ..).mp h
  obtain ⟨z,hz,h⟩ := (possible_bind_iff ..).mp h
  obtain ⟨v,_,he⟩ := (possible_bind_iff ..).mp h
  have e := (possible_ret_iff _ _).mp he
  subst ood
  exact ⟨z,Accumulator.samples_possible_length _ _ hz,rfl⟩

structure Closing (s : Standalone.Layout) (r : LocalPoint) (value : E)
    (ends : List (LocalPoint × E)) (ood : StackClaim) where
  extra : List WeightedEndpoint
  endpoints : extra.map (fun (p,v,_) ↦ (p,v)) = ends
  empty_check : !s.header.tiles.isEmpty ∨ value = 0
  point : List E
  result : E
  sumcheck_read : PossibleReturn
    (sumcheck (target value extra) 3 (List.replicate (s.header.wordBits.toNat+6) none)) (point,result)
  point_length : point.length = s.header.wordBits.toNat + 6
  witness : E
  product_check : result = weight s r extra point * witness
  slices : List E
  slice_count : slices.length = 64
  slice_check : dot (eqKernel (point.take 6)) slices = witness
  draws : List E
  draw_count : draws.length = 16
  whir : let words := point.drop 6
         let mapped := mapResult words slices draws
         PossibleReturn (verifyStackedOpening s.stack s.statement.logInvRate.toNat
           [paddedClaim words mapped.1 mapped.2,ood]) ()

theorem closing_of_return {s r value ends ood}
    (h : PossibleReturn (Standalone.openTiled s r value ends ood) ()) :
    Nonempty (Closing s r value ends ood) := by
  unfold Standalone.openTiled at h
  obtain ⟨extra,hex,h⟩ := (possible_bind_iff ..).mp h
  obtain ⟨⟨⟩,empty,h⟩ := (possible_bind_iff ..).mp h
  obtain ⟨⟨⟩,_,h⟩ := (possible_bind_iff ..).mp h
  obtain ⟨⟨p,v⟩,hs,h⟩ := (possible_bind_iff ..).mp h
  obtain ⟨w,_,h⟩ := (possible_bind_iff ..).mp h
  obtain ⟨⟨⟩,hc,h⟩ := (possible_bind_iff ..).mp h
  obtain ⟨slices,hslice,h⟩ := (possible_bind_iff ..).mp h
  obtain ⟨⟨⟩,hdot,h⟩ := (possible_bind_iff ..).mp h
  obtain ⟨mapped,hm,last⟩ := (possible_bind_iff ..).mp h
  obtain ⟨draws,hcount,rfl⟩ := ring_draws hm
  exact ⟨⟨extra,endpoint_origins hex,(possible_require_iff _).mp empty,p,v,hs,
    by simpa using Accumulator.sumcheck_possible_length _ _ _ _ _ hs,
    w,(possible_require_iff _).mp hc,slices, SharedRound.read_length _ _ hslice,
    (possible_require_iff _).mp hdot,draws,hcount,last⟩⟩

end RCSModel.Soundness.Opening
end
