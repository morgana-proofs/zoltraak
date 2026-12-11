module

public import RCSModel.Recursive.ComponentsMaskData
public import RCSModel.Accumulator.ByteGame

/-! Component 29 evaluates one compressed quadratic sumcheck round of the
deferred-matrix fold. The challenge is the two output lanes of its Keccak
call and must equal the coordinate prescribed by the fold-root call. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production LeanVM.Parameters

def foldLimbPorts (start count : Nat) : Array PortWord :=
  Array.ofFn fun i : Fin count ↦ .witness (start+i.val)

def foldRoundMix : NativeForm :=
  {terms := (pairForm 9 10).terms ++ (pairForm 15 16).terms ++ (pairForm 42 43).terms}

def foldRoundComponent : R1cs where
  witnessWords := 48
  bitWords := 0
  boolean := #[]
  native := #[#[{},{},flagForm #[11,17]],#[{},{},flagForm #[12,18]],
    #[pairForm 17 18,pairForm 15 16,pairForm 42 43],#[pairForm 17 18,foldRoundMix,pairForm 44 45],
    #[{},{},flagForm #[13,44,46]],#[{},{},flagForm #[14,45,47]]]
  sends := #[#[.constant 0,.constant 19] ++ foldLimbPorts 13 2 ++ #[.constant 0,.constant 1] ++
    foldLimbPorts 15 2 ++ #[.constant 0,.constant 1] ++ Array.replicate 8 (.constant 0) ++
    foldLimbPorts 0 9 ++ foldLimbPorts 17 25]
  receives := #[#[.constant 0,.constant 29] ++ foldLimbPorts 0 13 ++ foldLimbPorts 33 9 ++ foldLimbPorts 46 2]

def certifyFoldRound (source : CheckedProgram) : Except String (PLift
    (source.data.components[29]? = some (.r1cs foldRoundComponent))) :=
  if h : source.data.components[29]? = some (.r1cs foldRoundComponent) then .ok ⟨h⟩
  else .error "recursive matrix-fold round descriptor changed"

noncomputable def fieldPair (w : Nat → F128) (i : Nat) : F128 := w i + y * w (i+1)

/-- The six actual gate rows enforce the compressed polynomial equation for
any satisfying shared frame, including arbitrary nondeterministic coefficients. -/
theorem fold_round_frame (frame : Frame (64*48)) (holds : (foldRoundComponent.toConcrete bus).field.Holds frame.toField) :
    let w := readNative 0 (wordsOfFrame frame)
    fieldPair w 11 = fieldPair w 17 ∧ fieldPair w 46 =
      (Accumulator.TensorSemantics.roundPolynomial (fieldPair w 9) (fieldPair w 13) (fieldPair w 15)).eval
        (fieldPair w 17) := by
  let w := readNative 0 (wordsOfFrame frame)
  let v := nativeFormValue 0 (wordsOfFrame frame)
  have empty : v {} = 0 := by simp [v,nativeFormValue,show coefficient (0,0)=0 from rfl]
  have h0 : v {} * v {} = v (flagForm #[11,17]) := native_row_equation foldRoundComponent (0 : Fin 6) _ _ _ rfl frame holds
  have h1 : v {} * v {} = v (flagForm #[12,18]) := native_row_equation foldRoundComponent (1 : Fin 6) _ _ _ rfl frame holds
  have h2 : v (pairForm 17 18) * v (pairForm 15 16) = v (pairForm 42 43) :=
    native_row_equation foldRoundComponent (2 : Fin 6) _ _ _ rfl frame holds
  have h3 : v (pairForm 17 18) * v foldRoundMix = v (pairForm 44 45) :=
    native_row_equation foldRoundComponent (3 : Fin 6) _ _ _ rfl frame holds
  have h4 : v {} * v {} = v (flagForm #[13,44,46]) := native_row_equation foldRoundComponent (4 : Fin 6) _ _ _ rfl frame holds
  have h5 : v {} * v {} = v (flagForm #[14,45,47]) := native_row_equation foldRoundComponent (5 : Fin 6) _ _ _ rfl frame holds
  have pair (i : Nat) : v (pairForm i (i+1)) = fieldPair w i := pairForm_eval _ _ _ _
  have mix : v foldRoundMix = fieldPair w 9 + fieldPair w 15 + fieldPair w 42 := by
    have second : coefficient (0,1) = y := by change E.ofLimbs 0 1 = y; simp [ofLimbs_eq]
    simp [v,w,foldRoundMix,nativeFormValue,pairForm,fieldPair,second,show coefficient (1,0)=1 from rfl,
      show coefficient (0,0)=0 from rfl]
    ring
  rw [empty,zero_mul] at h0 h1 h4 h5
  simp only [v,flagForm_eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h0 h1 h4 h5
  change 0 = w 11 + w 17 at h0
  change 0 = w 12 + w 18 at h1
  change 0 = w 13 + (w 44 + w 46) at h4
  change 0 = w 14 + (w 45 + w 47) at h5
  have same (a b c : F128) (h : 0 = a+(b+c)) : c = a+b := by
    apply CharTwo.add_eq_zero.mp
    simpa only [add_comm,add_left_comm,add_assoc] using h.symm
  rw [pair 17,pair 15,pair 42] at h2
  rw [pair 17,mix,pair 44,← h2] at h3
  change fieldPair w 11 = fieldPair w 17 ∧ _
  constructor
  · change w 11 + y*w 12 = w 17 + y*w 18
    rw [CharTwo.add_eq_zero.mp h0.symm,CharTwo.add_eq_zero.mp h1.symm]
  · have next : fieldPair w 46 = fieldPair w 13 + fieldPair w 44 := by
      change w 46 + y*w 47 = (w 13+y*w 14)+(w 44+y*w 45)
      rw [same _ _ _ h4,same _ _ _ h5]
      ring
    rw [next,← h3,Accumulator.TensorSemantics.roundPolynomial_eval]
    simp only [LeanVM.Protocol.Verifier.polyEval,List.foldr_cons,List.foldr_nil]
    ring

end RCSModel.Recursive.Components
