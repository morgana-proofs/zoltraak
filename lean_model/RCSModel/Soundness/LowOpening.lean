module

public import RCSModel.Soundness.LowCertificate

/-! From the three low-coordinate cube claims to the committed ordinary and
Keccak endpoint reads. The scalar supplied after the last challenge must
open the same Boolean channel combination as the one in the sumcheck. -/
@[expose] public section
namespace RCSModel.Soundness.LowRounds

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.Params
open RCSModel.Standalone RCSModel.Accumulator RCSModel.Accumulator.PublicPrefix
open RCSModel.Soundness.GateTail RCSModel.Soundness.ChannelBatch
open RCSModel.Soundness.MatrixAction RCSModel.Soundness.Opening

def endpointsOK (s : Standalone.Layout) (w : Nat → UInt64) (g : GateResult) : Prop :=
  ∀ i, endpointError s w g.endpoints i = 0

def nativeEq (tau : LocalPoint) (g : GateResult) (y : List E) : E :=
  eqEval tau.a g.operands.native * eqEval tau.y y * eqEval tau.z g.components

def suffix (s : Standalone.Layout) (f : Frontier) (g : GateResult) (tau : LocalPoint)
    (bit : List E) (mu : List E) (a b c : E) (ood : StackClaim) (out : List E × LowClaims E) :
    VerifierProgram TensorClaim := do
  let v ← VerifierProgram.readScalar
  VerifierProgram.require (out.2.boolean = multilinearEval mu out.1 * v)
  let y := out.1 ++ g.instances
  let claim ← gateTail s f {g with instances := y} out.2.native (nativeEq tau g y) out.2.bus bit
    (some ([a,b,c],v))
  openGateWitness s claim ood

theorem terminal {s : Standalone.Layout} (w : Nat → UInt64) (g : GateResult)
    (tau : LocalPoint) (f : Frontier) (mu : List E) (a b c : E) (bit : List E)
    (low : List E) (vs : LowClaims E) (v : E) (table : mu.length=16) (width : low.length=4)
    (accepted : vs.boolean = multilinearEval mu low * v)
    (bad : ¬Alive (fun _ : Unit ↦ operands s w g tau f mu a b c)
      (fun _ ↦ endpointsOK s w g) 0 low vs ()) :
    wrongTail s w f {g with instances := low++g.instances} vs.native
      (nativeEq tau g (low++g.instances)) vs.bus bit (some ([a,b,c],v)) := by
  by_contra good
  simp only [wrongTail,not_or,not_not,not_exists] at good
  apply bad
  refine ⟨fun k ↦ ?_,good.2.2.2⟩
  cases k with
  | native =>
    change vs.native = nativeValue s w {g with instances := (low++[])++g.instances}
      (nativeEq tau g ((low++[])++g.instances))
    simpa only [List.append_nil] using good.1
  | bus =>
    change vs.bus = busValue s w f {g with instances := (low++[])++g.instances}
    simpa only [List.append_nil] using good.2.2.1
  | boolean =>
    change vs.boolean = laneWeight mu (low++[]) * _
    rw [List.append_nil,laneWeight_eq table width]
    exact accepted.trans (congrArg (multilinearEval mu low * ·) good.2.1)

theorem readsMoves {p : VerifierProgram α} (reads : ReadsOnly p) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) p := by
  induction reads with
  | ret => trivial
  | read k all ih => exact ih

theorem movesLow (n : Nat) (pre : List E) (v : LowClaims E) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (lowRounds n pre v) := by
  induction n generalizing pre v with
  | zero => trivial
  | succ n ih =>
    rw [unfold_round]
    exact Moves.seq' (readsMoves (readsMessages v)) fun m _ x ↦ ih _ (m.evaluate x)

noncomputable def openingSpec {s : Standalone.Layout} (valid : s.valid = true)
    (keyOk : s.key.admissible = true) (W : Word) (f : Frontier) (g : GateResult) (tau : LocalPoint)
    (bit mu : List E) (table : mu.length = 16) (a b c : E) (vs : LowClaims E) (ood : StackClaim)
    (unique : (answering s.stack s.statement.logInvRate.toNat W ood).Subsingleton)
    (multi : IsMultiaffine s.stack ood.1) :
    let S := answering s.stack s.statement.logInvRate.toNat W ood
    let F := fun q ↦ operands s (candidateWords q) g tau f mu a b c
    let carry := fun q ↦ endpointsOK s (candidateWords q) g
    Spec (sharedLow vs >>= suffix s f g tau bit mu a b c ood)
      (fun h ↦ rootShape s.stack s.statement.logInvRate.toNat W h ∧ ∀ q ∈ S, ¬Alive F carry 4 [] vs q)
      (fun tensor _ ↦ s.key.freshValue tensor ≠ tensor.value) εmsg 0 0 := by
  intro S F carry
  let rate := s.statement.logInvRate.toNat
  let root := rootShape s.stack rate W
  have sc := roundsSpec (C := fun _ ↦ S) (fun _ _ _ ↦ rfl) (fun _ ↦ Set.ncard_le_one_iff_subsingleton.mpr unique)
    F carry 4 [] vs
  have saved := EndToEnd.Sound.Spec.frame sc root
    (keep_commits (movesLow 4 [] vs) (fun cs ↦ ShapeOK₀ s.stack rate cs ∧ wordOf cs 0 = W))
  refine (saved.mono (fun _ h ↦ ⟨h.2,h.1⟩) (fun _ _ h ↦ h) le_rfl le_rfl le_rfl).bind' ?_
  rintro ⟨low,values⟩
  let P := fun h ↦ (low.length = 4 ∧ ∀ q ∈ S, ¬Alive F carry 0 low values q) ∧ root h
  have rd : Spec VerifierProgram.readScalar P (fun _ ↦ P) εmsg 0 0 :=
    Spec.readE (fun _ x h ↦ ⟨h.1,rootShape_read h.2 x⟩) zero_le
  unfold suffix
  simp only [VerifierProgram.bind_eq]
  refine rd.bind' fun v ↦ ?_
  let y := low++g.instances
  let g' := {g with instances := y}
  let eq := nativeEq tau g y
  let merged := some ([a,b,c],v)
  let Q := fun h ↦ root h ∧ ∀ q ∈ S, wrongTail s (candidateWords q) f g' values.native eq values.bus bit merged
  have check : Spec (VerifierProgram.require (values.boolean = multilinearEval mu low * v)) P
      (fun _ ↦ Q) εmsg 0 0 := Spec.require fun _ h ok ↦ ⟨h.2,fun q hq ↦
        terminal _ g tau f mu a b c bit low values v table h.1.1 ok (h.1.2 q hq)⟩
  exact check.bind' fun _ ↦ gateTailOpeningSpec valid keyOk W f g' _ eq _ bit merged
    (by simp [merged]) ood unique multi

end RCSModel.Soundness.LowRounds
end
