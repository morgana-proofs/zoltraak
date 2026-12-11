module

public import RCSModel.XMSS.LeafHashBytes
public import RCSModel.XMSS.LeafSpongeWalk
public import RCSModel.XMSS.StateStep

/-! The public WOTS output equals the pinned leaf hash of the 64 recovered
chain endpoints. All eight states come from reached, constrained visits. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open LeanVM.Semantics
open RCSModel.AbstractPermCS RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

private theorem foldVisits {α : Type} (n : Nat) (st : Fin (n+1) → α) (step : Fin n → α → α)
    (next : ∀ i : Fin n, step i (st i.castSucc)=st i.succ) :
    (List.finRange n).foldl (fun s i => step i s) (st 0)=st (Fin.last n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ_last,List.foldl_append,List.foldl_map,List.foldl_cons,List.foldl_nil]
    have first := ih (fun i => st i.castSucc) (fun i => step i.castSucc) (fun i => next i.castSucc)
    exact (congrArg (step (Fin.last n)) first).trans (next (Fin.last n))

set_option maxHeartbeats 1000000 in
theorem LeafExecution.recovered_leaf {source : CheckedProgram} (r : LeafExecution source)
    (receipts : LeafReceipts source) (wots : WotsCallees source) (chain : ChainCallees source)
    {entry first key digest} (s : WotsSequence r.cert r.trace r.width entry first key digest) :
    messageDigestAt entry 10 (by have := r.width; omega) =
      LeanXmss.Verification.leafHash (m := Id) keccakF1600 (messageDigestAt entry 3 (by have := r.width; omega))
        key s.formatterEndpoints := by
  have width := r.width
  obtain ⟨walk⟩ := r.spongeWalk receipts wots s
  let state (m : Message source.data.config.bus_words) : KeccakState :=
    Vector.ofFn fun i => m ⟨3+i.val,by omega⟩
  let input (a : Fin 8) := state ((walk.block a).sponge.ports.receive (1 : Fin 2))
  let out (a : Fin 8) := state ((walk.block a).sponge.ports.send (1 : Fin 2))
  have step (a : Fin 8) : out a = absorbRateWords (input a) (s.rateWords a) := by
    let b := walk.block a
    let v := b.sponge
    have ok := v.valid r.valid
    have child := keccakCall_of_send r.cert.sponges chain r.trace r.valid rfl r.width _
      (v.sent (0 : Fin 2)) (sent_constant spongeFull v.ports ok (0 : Fin 2) _ 0 rfl)
      (sent_constant spongeFull v.ports ok (0 : Fin 2) _ 19 rfl)
    have transition : out a = keccakF1600 (fullSpongeInput (by omega) v.ports) := by
      apply Vector.ext
      intro i hi
      simp only [out,state,Vector.getElem_ofFn]
      exact spongeFull_state_step r.width v.ports ok child ⟨i,hi⟩
    rw [transition]
    unfold absorbRateWords
    apply congrArg keccakF1600
    apply Vector.ext
    intro i hi
    simp only [fullSpongeInput,Vector.getElem_ofFn,input,state]
    by_cases rate : i < 17
    · simp only [rate,↓reduceDIte,↓reduceIte]
      have word : (s.rateWords a).getD i 0 = s.rateValue (leafWord a ⟨i,rate⟩) := by
        simp [WotsSequence.rateWords,List.getD_eq_getElem?_getD,rate]
      rw [s.rate_lane a b ⟨i,rate⟩,word]
      exact UInt64.xor_comm _ _
    · simp only [rate,↓reduceDIte,↓reduceIte]
      rfl
  have first : input 0=Vector.replicate 25 0 := by
    apply Vector.ext
    intro i hi
    simpa only [input,state,Vector.getElem_ofFn,Vector.getElem_replicate] using walk.initial ⟨i,hi⟩
  have links (i : Fin 7) : out i.castSucc=input i.succ := congrArg state (walk.link i).symm
  have pathFold := foldVisits 7 input (fun i st => absorbRateWords st (s.rateWords i.castSucc))
    (fun i => (step i.castSucc).symm.trans (links i))
  rw [first] at pathFold
  rw [s.leafHashRate]
  dsimp only
  rw [pathFold,show (Fin.last 7 : Fin 8)=7 by decide,← step 7]
  simpa only [out,state,Vector.getElem_ofFn,messageDigestAt] using walk.leaf

end RCSModel.XMSS.Production
end
