module

public import RCSModel.Soundness.SharedRound
public import RCSModel.Accumulator.Correctness
public import LeanVM.Protocol.EndToEnd.Front.LayoutArith
public import LeanVM.Protocol.ToCompPoly.ProductTree
public import LeanVM.Protocol.ToArkLib.Whir.Ood

/-! The two-sided bus product tree. The verifier combines its two roots,
checks the product of each group of descendants, and interpolates at fresh
low coordinates before walking to the next layer. -/

@[expose] public section
namespace RCSModel.Soundness.ProductLayer

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier RCSModel.VerifierProgramLogic RCSModel.Standalone
open CompPoly CMlPolynomialEval OracleComp
open scoped ENNReal

/-- Every recursive step on the byte verifier's path records its actual
sumcheck, both descendant lists, their checked products and their common
interpolation point. An odd remaining height starts with a binary step. -/
inductive Walk : Nat → List E → List E → List E × List E → Prop where
  | done (p v : List E) : Walk 0 p v (p,v)
  | step {n width : Nat} (live : 0 < n) (radix : width = if n%2 = 1 then 1 else 2)
      {p vs x left right y : List E} {mix value : E} {out : List E × List E}
      (rounds : PossibleReturn (sumcheck (polyEval vs mix) (2^width+1) (p.map some)) (x,value))
      (lwidth : left.length = 2^width) (rwidth : right.length = 2^width)
      (checked : value = prodE left + mix * prodE right) (sampled : y.length = width)
      (next : Walk (n-width) (y++x) [multilinearEval left y,multilinearEval right y] out) :
      Walk n p vs out

theorem walk_of_return (n : Nat) (p vs : List E) (out : List E × List E)
    (accepted : PossibleReturn (productRounds n p vs) out) : Walk n p vs out := by
  induction n using Nat.strong_induction_on generalizing p vs out with
  | ind n ih =>
    rw [productRounds] at accepted
    by_cases empty : n = 0
    · subst n
      simp only [dite_true] at accepted
      rw [← (possible_ret_iff _ _).mp accepted]
      exact .done _ _
    · simp only [dite_eq_right empty] at accepted
      let width := if n%2 = 1 then 1 else 2
      have less : n-width < n := by dsimp [width]; split <;> omega
      simp only [possible_bind_iff,beq_iff_eq] at accepted
      obtain ⟨mix,_,⟨x,value⟩,rounds,left,hl,right,hr,⟨⟩,hc,⟨⟩,_,y,hy,next⟩ := accepted
      exact .step (Nat.pos_of_ne_zero empty) rfl rounds (SharedRound.read_length _ _ hl)
        (SharedRound.read_length _ _ hr) ((possible_require_iff _).mp hc)
        (Accumulator.samples_possible_length _ _ hy) (ih _ less _ _ _ next)

theorem Walk.shape {n p vs out} (path : Walk n p vs out) (sides : vs.length = 2) :
    out.1.length = p.length + n ∧ out.2.length = 2 := by
  induction path with
  | done => simpa using sides
  | @step n width live radix p vs x left right y mix value out rounds _ _ _ sampled _ ih =>
    have hx := Accumulator.sumcheck_possible_length _ _ _ _ _ rounds
    have hw : width ≤ n := by rw [radix]; split <;> omega
    have h := ih rfl
    simp only [List.length_map,List.length_append,sampled] at hx h
    exact ⟨by omega,h.2⟩

/-- The initial products authenticate the public boundary before being
reduced to a pair at the full instance/component/slot point. -/
theorem frontier_of_return (s : Standalone.Layout) (f : Frontier)
    (accepted : PossibleReturn (frontier s) f) :
    f.gamma.length = s.key.tupleWords ∧
    ∃ left right : E, ∃ values : List E,
      left * (s.boundary f.gamma f.beta).1 = right * (s.boundary f.gamma f.beta).2 ∧
      Walk (s.header.instanceBits.toNat+s.key.componentBits+(s.key.slotBits-1))
        [] [left,right] (f.point,values) ∧
      f.point.length = s.header.instanceBits.toNat+s.key.componentBits+(s.key.slotBits-1) ∧
      values.length = 2 ∧ f.value = polyEval values f.mix := by
  unfold Standalone.frontier at accepted
  simp only [possible_bind_iff] at accepted
  obtain ⟨⟨⟩,_,gamma,hg,beta,_,left,_,right,_,⟨⟩,boundary,⟨p,v⟩,walk,mix,_,ret⟩ := accepted
  have same := (possible_ret_iff _ _).mp ret
  subst f
  have path := walk_of_return _ _ _ _ walk
  have shape := path.shape rfl
  exact ⟨Accumulator.samples_possible_length _ _ hg,left,right,v,
    (possible_require_iff _).mp boundary,path,by simpa using shape.1,shape.2,rfl⟩

/-- A false pair of roots survives their affine combination for at most one
value of the fresh combiner. This also covers a false left root with an
honest right root, which cannot pass this check. -/
theorem pair_collision (a b u v : E) (wrong : (a,b) ≠ (u,v)) :
    Pr{let mix ← $ᵗ E}[polyEval [a,b] mix = polyEval [u,v] mix] ≤
      1 / (Fintype.card E : ℝ≥0∞) := by
  have count : (Finset.univ.filter (fun mix : E ↦ polyEval [a,b] mix = polyEval [u,v] mix)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hy).2
    simp only [polyEval,List.foldr_cons,List.foldr_nil,zero_mul,zero_add] at h1 h2
    have h : (b-v)*(x-y) = 0 := by linear_combination h1-h2
    rcases mul_eq_zero.mp h with h | h
    · have e := sub_eq_zero.mp h
      subst v
      exact False.elim (wrong (Prod.ext (add_left_cancel h1) rfl))
    · exact sub_eq_zero.mp h
  simpa using (SampleableType.prEvent_uniformSample_le_div_iff (c := 1) _).mpr count

/-- With honest descendant evaluations, the next actual wire claim is the
full next-layer MLE at the prepended point, in the same low-bit order. -/
theorem interpolate_children {m width : Nat} (table : CMlPolynomialEval E (m+width))
    (x : Vector E m) (y : Vector E width) :
    multilinearEval (Vector.ofFn (fun c ↦ evalMle table (childPoint width c x))).toList y.toList =
      multilinearEval table.toList (y.toList ++ x.toList) := by
  rw [EndToEnd.Front.multilinearEval_eq_evalMle, ← evalMle_cast_append]
  rw [← EndToEnd.Front.multilinearEval_eq_evalMle]
  congr 1
  change ((y ++ x).toArray).toList = y.toArray.toList ++ x.toArray.toList
  simp

/-- If a wrong terminal sumcheck claim passes the descendant-product
equation, both interpolated tree claims can become true at at most
`width * |E|^(width-1)` low points. The two trees share this draw. -/
theorem descendant_collisions {width : Nat} (left right honestL honestR : CMlPolynomialEval E width)
    (value mix : E) (checked : value = prodE left.toList + mix * prodE right.toList)
    (falseValue : value ≠ prodE honestL.toList + mix * prodE honestR.toList) :
    (Finset.univ.filter (fun y : Vector E width ↦
      multilinearEval left.toList y.toList = multilinearEval honestL.toList y.toList ∧
      multilinearEval right.toList y.toList = multilinearEval honestR.toList y.toList)).card ≤
      width * Fintype.card E ^ (width-1) := by
  simp only [EndToEnd.Front.multilinearEval_eq_evalMle]
  by_cases different : left = honestL
  · have wrong : right ≠ honestR := by
      rintro rfl
      exact falseValue (different ▸ checked)
    apply (Finset.card_le_card _).trans (Whir.card_evalMle_eq_le wrong)
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hy).2.2⟩
  · apply (Finset.card_le_card _).trans (Whir.card_evalMle_eq_le different)
    intro y hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hy).2.1⟩

end RCSModel.Soundness.ProductLayer
