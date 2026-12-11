module

public import RCSModel.Soundness.KeccakFirstClaim

/-! The verifier's first random query and scalar read. A false PermCS receipt
can survive only by making the committed and computed endpoints agree on
that query, or by leaving a false χ claim or a false tiled opening. -/
@[expose] public section
namespace RCSModel.Soundness.KeccakOutput

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open RCSModel.Standalone RCSModel.Accumulator TensorSemantics KeccakEndpoints Finset
open scoped ENNReal

def makeFirst (s : Standalone.Layout) (id instBits : Nat) (point : List E) (v : E) :
    LocalPoint × ChiClaim :=
  let inst := point.take instBits
  let wire := point.drop (instBits+1)
  let half := point.getD instBits 0
  (statePoint s id inst wire half true,nativeFirst v inst wire half)

def firstProgram (s : Standalone.Layout) (id instBits : Nat) : VerifierProgram (LocalPoint × ChiClaim) := do
  let point ← Standalone.query (instBits+1+11)
  let v ← VerifierProgram.readScalar
  return makeFirst s id instBits point v

/-- The actual prefix executes this query and read before its eleven private
χ rounds. The remaining round runs alongside the ordinary components. -/
theorem selected_prefix (s : Standalone.Layout) (id : Nat) (c : Component) (count : UInt32)
    (selected : (s.key.components.zip s.statement.counts).zipIdx.find?
      (fun ((k,n),_) ↦ k.keccak && n != 0) = some ((c,count),id)) :
    readPrefix s = (do
      let first ← liftM (firstProgram s id (log2Ceil count.toNat))
      let last ← (List.range 11).reverse.foldlM (fun q d ↦ chiRound count.toNat (d+1) false q) first.2
      return some ⟨id,count.toNat,(first.1,first.2.value),last⟩) := by
  simp only [readPrefix,selected,firstProgram,liftM_bind,liftM_pure,bind_assoc,pure_bind,
    makeFirst,nativeFirst,lowWeights]

def bothTrue (s : Standalone.Layout) (words : Nat → UInt64) (id instBits : Nat)
    (result : LocalPoint × ChiClaim) : Prop :=
  result.2.value = Opening.endpointRead s words result.1 ∧
    KeccakTerminal.TrueClaim (KeccakRewind.stages (initialStates s words id)
      (s.statement.counts.getD id 0).toNat 12) (instBits-4) result.2

theorem makeFirst_shape (s : Standalone.Layout) (id instBits : Nat) (q : List E) (v : E)
    (len : q.length = instBits+12) : KeccakTerminal.Shape (instBits-4) (makeFirst s id instBits q v).2 := by
  have lt : instBits ≤ q.length := by omega
  have low : ((q.take instBits).take 4).length ≤ 4 := by simp
  have bounded : (eqKernel ((q.take instBits).take 4)).length ≤ 16 := by
    rw [eqKernel_length]; exact Nat.pow_le_pow_right (by decide : 0 < 2) low
  constructor
  · change (lowWeights (q.take instBits)).length = 16
    simp only [lowWeights,List.length_append,List.length_replicate]
    omega
  · constructor
    · change (q.getD instBits 0 :: (q.take instBits).drop 4).length = instBits-4+1
      simp only [List.length_cons,List.length_drop,List.length_take,Nat.min_eq_left lt]
    · change (q.drop (instBits+1)).length = 11
      rw [List.length_drop,len]; omega

theorem sample_agrees {s : Standalone.Layout} (valid : s.valid = true) (keyOk : s.key.admissible = true)
    (words : Nat → UInt64) {id : Nat} {c : Component} (comp : s.key.components[id]? = some c)
    (keccak : c.keccak = true) (instBits : Nat) (q : List E) (len : q.length = instBits+1+11)
    (v : E) (wireWidth : 13 ≤ s.key.inputBits) (instWidth : instBits ≤ s.header.instanceBits.toNat)
    (idInside : id < 2^s.key.componentBits) (sound : bothTrue s words id instBits (makeFirst s id instBits q v)) :
    ∑ i ∈ range (2^(instBits+1+11)), eqAt q i * difference s words id instBits i = 0 := by
  let inst := q.take instBits
  let wire := q.drop (instBits+1)
  let h := q.getD instBits 0
  have short : instBits < q.length := by omega
  have wi : wire.length = 11 := by dsimp [wire]; rw [List.length_drop,len]; omega
  have il : inst.length = instBits := by simp [inst,short.le]
  have pieces : inst ++ h :: wire = q := by
    rw [show h = q[instBits] by simp [h,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem short]]
    simpa only [inst,wire,← List.drop_eq_getElem_cons short] using List.take_append_drop instBits q
  let states := KeccakRewind.stages (initialStates s words id) (s.statement.counts.getD id 0).toNat 12
  have truth := sound.2
  change v = claimSum states (instBits-4) (KeccakPacking.rotate (nativeFirst v inst wire h).pack)
    (nativeFirst v inst wire h).mu (nativeFirst v inst wire h).weights at truth
  have pwidth : (inst.drop 4).length = instBits-4 := by simp [il]
  rw [← pwidth,first_sum states v inst wire h wi] at truth
  have top : v = Opening.endpointRead s words (statePoint s id inst wire h true) := sound.1
  have δ := difference_eval valid keyOk words comp keccak inst wire h wi wireWidth (il ▸ instWidth) idInside
  rw [pieces,il,wi,← top] at δ
  exact δ.trans (sub_eq_zero.mpr truth)

noncomputable def firstSpecification {β : Type} [Finite β] {C : List Ev → Set β} {L : Nat} {ε T : ENNReal}
    (stable : Stable C) (size : ∀ hist, (C hist).ncard ≤ L) (carry : β → Prop)
    {s : Standalone.Layout} (valid : s.valid = true) (keyOk : s.key.admissible = true)
    (words : β → Nat → UInt64) {id : Nat} {c : Component} (comp : s.key.components[id]? = some c)
    (keccak : c.keccak = true) (fits : 52 ≤ s.key.tupleWords) (instBits : Nat)
    (countFits : (s.statement.counts.getD id 0).toNat ≤ 2^instBits)
    (wireWidth : 13 ≤ s.key.inputBits) (instWidth : instBits ≤ s.header.instanceBits.toNat)
    (idInside : id < 2^s.key.componentBits)
    (budget : (2:ENNReal)⁻¹ ^ grindingBits (instBits+12) * ((L:ENNReal)*errE (instBits+12)+T) ≤ ε)
    (tailBound : T ≤ ε) :
    Spec (firstProgram s id instBits)
      (Doomed C (fun q ↦ (∀ y < (s.statement.counts.getD id 0).toNat,
        (R1CSKeccakPermCS.keccakComponent id.toUInt64 fits).relation
          ⟨Fin.elim0,fun _ ↦ receipt s (words q) id y⟩) ∧ carry q))
      (fun out hist ↦ KeccakTerminal.Shape (instBits-4) out.2 ∧
        Doomed C (fun q ↦ bothTrue s (words q) id instBits out ∧ carry q) hist) ε
      (if grindingBits (instBits+12) = 0 then (L:ENNReal)*errE (instBits+12)+T else 0) T := by
  unfold firstProgram
  let δ := fun q ↦ difference s (words q) id instBits
  refine ((sampled stable size δ carry (instBits+12) budget).mono (fun _ doom ↦ Doomed.mono doom ?_)
    (fun _ _ h ↦ h) le_rfl le_rfl (zero_le : (0:ENNReal) ≤ T)).bind' fun point ↦ ?_
  · intro q good
    refine ⟨fun y live ↦ ?_,good.2⟩
    by_contra bad
    obtain ⟨j,inside,nonzero⟩ := nonzero_of_invalid fits valid (words q) id y instBits live
      (live.trans_le countFits) wireWidth instWidth bad
    exact nonzero (good.1 j inside)
  · refine (Spec.readE (Pre := fun hist ↦ point.length = instBits+12 ∧ Doomed C (fun q ↦
        (∑ j ∈ range (2^(instBits+12)), eqAt point j * δ q j) = 0 ∧ carry q) hist)
      (Post := fun v hist ↦ KeccakTerminal.Shape (instBits-4) (makeFirst s id instBits point v).2 ∧
        Doomed C (fun q ↦ bothTrue s (words q) id instBits (makeFirst s id instBits point v) ∧ carry q) hist)
      (fun _ v pre ↦ ⟨makeFirst_shape s id instBits point v pre.1,
        (Doomed.append stable rfl).mpr (Doomed.mono pre.2 fun q ok ↦
        ⟨sample_agrees valid keyOk (words q) comp keccak instBits point pre.1 v wireWidth instWidth idInside ok.1,ok.2⟩)⟩)
      tailBound).bind' fun v ↦ ?_
    exact Spec.ret (Post := fun out hist ↦ KeccakTerminal.Shape (instBits-4) out.2 ∧
      Doomed C (fun q ↦ bothTrue s (words q) id instBits out ∧ carry q) hist)
      (makeFirst s id instBits point v)

end RCSModel.Soundness.KeccakOutput
end
