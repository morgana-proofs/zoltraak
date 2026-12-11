module

public import RCSModel.Accumulator.UniversalRom

/-! A proof-only relabeling of permutation inputs moves the public seeding
digest into the pinned compiler's digest view. Native bytes are unchanged. -/
@[expose] public section
namespace RCSModel.Accumulator.SeedPermutation

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom

def swapIndex (i : Fin 25) : Fin 25 :=
  if h : i.val < 4 then ⟨i.val+4,by omega⟩
  else if h' : i.val < 8 then ⟨i.val-4,by omega⟩ else i

def swapChunks (state : KeccakState) : KeccakState := Vector.ofFn fun i ↦ state.get (swapIndex i)

theorem swapIndex_involutive (i : Fin 25) : swapIndex (swapIndex i) = i := by
  apply Fin.ext
  fin_cases i <;> rfl

theorem swapChunks_involutive (state : KeccakState) : swapChunks (swapChunks state) = state := by
  ext i hi
  simp only [swapChunks,Vector.getElem_ofFn,Vector.get_ofFn]
  rw [swapIndex_involutive]
  exact Vector.get_eq_getElem _ _

theorem swapChunks_capacity (state : KeccakState) : capOf (swapChunks state) = capOf state := by
  funext i
  change Keccak.lane (swapChunks state) (16+i.val) = Keccak.lane state (16+i.val)
  rw [swapChunks,lane_ofFn _ _ (by omega)]
  have fixed : swapIndex (⟨16+i.val,by omega⟩ : Fin 25) = ⟨16+i.val,by omega⟩ := by
    simp [swapIndex,show ¬16+i.val < 4 by omega,show ¬16+i.val < 8 by omega]
  rw [fixed]
  rw [Vector.get_eq_getElem]
  simp only [Keccak.lane,Array.getD,show 16+i.val < state.toArray.size by simpa using (show 16+i.val < 25 by omega),
    dite_true]
  rfl

theorem swapChunks_seed (id digest : Digest256) : swapChunks (seedInput id digest) = seedInput digest id := by
  ext i hi
  interval_cases i <;> simp [swapChunks,swapIndex,seedInput]

noncomputable def input (state : KeccakState) : KeccakState :=
  if capOf state = 0 then swapChunks state else state

theorem input_capacity (state : KeccakState) : capOf (input state) = capOf state := by
  unfold input
  split
  · exact swapChunks_capacity state
  · rfl

theorem input_involutive (state : KeccakState) : input (input state) = state := by
  unfold input
  by_cases zero : capOf state = 0
  · rw [ite_eq_left zero,swapChunks_capacity,ite_eq_left zero,swapChunks_involutive]
  · rw [ite_eq_right zero,ite_eq_right zero]

noncomputable def equivalence : KeccakState ≃ KeccakState :=
  ⟨input,input,input_involutive,input_involutive⟩

theorem input_seed (id digest : Digest256) : input (seedInput id digest) = seedInput digest id := by
  rw [input,ite_eq_left (capOf_seedInput id digest),swapChunks_seed]

theorem input_nonzero (state : KeccakState) (nonzero : capOf state ≠ 0) : input state = state :=
  ite_eq_right nonzero

/-- After a nonzero-capacity sponge state, every genuine duplex input is fixed
by the relabeling. Initial hash/sponge blocks with zero capacity are not covered
by this lemma and must be handled separately in any shared-oracle transport. -/
theorem input_duplex (sponge : Sponge) (nonzero : capOf sponge.state ≠ 0) :
    input (duplexInput sponge) = duplexInput sponge :=
  input_nonzero _ (by rwa [capOf_duplexInput])

end RCSModel.Accumulator.SeedPermutation
end
