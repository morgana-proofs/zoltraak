module

public import RCSModel.XMSS.ShortBlockWords
public import RCSModel.Accumulator.Protocol

/-! A call on at most fifteen words uses one padded Keccak-256 block.
The fold seed and each digest link both fit in this case. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.XMSS.Production LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol LeanVM.Protocol.KeccakHash

private theorem digest_at (state : KeccakState) (i : Fin 4) :
    (#v[state[0],state[1],state[2],state[3]])[i.val] = state[i.val] := by
  fin_cases i <;> rfl

theorem fold_hash_call (fits : 52 ≤ bus) (m : Message bus) (call : KeccakCall fits m)
    (ws : List UInt64) (width : ws.length ≤ 15)
    (inputs : ∀ i : Fin 25, m ⟨2+i.val,by omega⟩ = (ws++shortTrailer ws.length).getD i.val 0) :
    ∀ i : Fin 4, m ⟨27+i.val,by omega⟩ =
      (Id.run (Accumulator.hashWordsWith (m := Id) keccakF1600 ws))[i.val] := by
  obtain ⟨s,actual,outputs⟩ := call.lanes fits m
  have state : s = shortHashState (ws.flatMap wordBytes) := by
    ext k hk
    exact ((actual ⟨k,hk⟩).symm.trans (inputs ⟨k,hk⟩)).trans (shortHashState_words_of_le ws width ⟨k,hk⟩).symm
  have short : (ws.flatMap wordBytes).length < rate := by
    rw [flatMap_wordBytes_length]
    change 8*ws.length < 136
    omega
  intro i
  change m _ = (keccak256 (ws.flatMap wordBytes))[i.val]
  rw [shortHash_digest _ short,← state,digest_at _ i]
  exact outputs ⟨i.val,by omega⟩

end RCSModel.Recursive.Components
