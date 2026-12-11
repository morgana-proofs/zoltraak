module

public import RCSModel.XMSS.ShortHash
public import LeanVM.Facts.Lanes

/-! Single-block Keccak for word-aligned messages with room for two distinct
padding lanes. XMSS and recursive transcript hashes share this encoding. -/
@[expose] public section
namespace RCSModel.XMSS.Production

open LeanVM.Semantics LeanVM.Protocol.KeccakHash

private theorem modifySuffix {α} (suffix : List α) (f : α → α) :
    ∀ (pre : List α) {i : Nat}, pre.length ≤ i →
      (pre ++ suffix).modify i f = pre ++ suffix.modify (i-pre.length) f
  | [], _, _ => by simp
  | _ :: pre, i+1, h => by
    simp [List.modify_succ_cons,modifySuffix suffix f pre (i := i) (by simpa using h)]

theorem flatMap_wordBytes_length (words : List UInt64) :
    (words.flatMap wordBytes).length = 8*words.length := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    simp [wordBytes,List.length_flatMap] at ih ⊢
    omega

def shortTrailer (words : Nat) : List UInt64 := [1] ++ List.replicate (15-words) 0 ++ [2^63]

set_option maxRecDepth 4096 in
theorem shortPadWords_of_le (ws : List UInt64) (width : ws.length ≤ 15) :
    padBlock (ws.flatMap wordBytes) = (ws ++ shortTrailer ws.length).flatMap wordBytes := by
  let bytes := ws.flatMap wordBytes
  change padBlock bytes = _
  rw [padBlock, modifySuffix _ _ bytes le_rfl, Nat.sub_self,
    modifySuffix _ _ bytes (by change bytes.length ≤ 135; dsimp [bytes]; rw [flatMap_wordBytes_length]; omega),
    List.flatMap_append]
  apply congrArg (bytes ++ ·)
  dsimp only [bytes]
  rw [flatMap_wordBytes_length]
  generalize ws.length = n at width ⊢
  interval_cases n <;> decide

theorem shortPadWords (ws : List UInt64) (width : ws.length = 8 ∨ ws.length = 10) :
    padBlock (ws.flatMap wordBytes) = (ws ++ shortTrailer ws.length).flatMap wordBytes :=
  shortPadWords_of_le ws (by omega)

theorem littleEndianLane_words_append : ∀ (ws : List UInt64) (rest : List UInt8) (k : Nat)
    (hk : k < ws.length), littleEndianLane (ws.flatMap wordBytes ++ rest) k = ws[k]
  | w :: ws, rest, 0, _ => by
    rw [List.flatMap_cons, List.append_assoc, littleEndianLane_wordBytes_append]
    rfl
  | w :: ws, rest, k+1, h => by
    have len : (wordBytes w).length = 8 := by simp [wordBytes]
    rw [littleEndianLane_eq_drop, List.flatMap_cons, List.append_assoc,
      show 8*(k+1) = (wordBytes w).length+8*k by omega, ← List.drop_drop,
      List.drop_left, ← littleEndianLane_eq_drop, littleEndianLane_words_append ws rest k (by simpa using h)]
    rfl

/-- The exact 25-lane state calculated by the pinned byte-oriented hash, including
the final high bit in lane 16 and all eight zero capacity lanes. -/
theorem shortHashState_words_of_le (ws : List UInt64) (width : ws.length ≤ 15)
    (i : Fin 25) :
    (shortHashState (ws.flatMap wordBytes))[i.val] =
      (ws ++ shortTrailer ws.length).getD i.val 0 := by
  have length : (ws++shortTrailer ws.length).length = 17 := by
    simp [shortTrailer]
    omega
  simp only [shortHashState,Vector.getElem_ofFn,shortPadWords_of_le ws width]
  by_cases rateLane : i.val < 17
  · rw [ite_eq_left rateLane, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (length ▸ rateLane)]
    simpa using littleEndianLane_words_append (ws++shortTrailer ws.length) [] i.val (length ▸ rateLane)
  · simp [rateLane, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega :
      (ws++shortTrailer ws.length).length ≤ i.val)]

theorem shortHashState_words (ws : List UInt64) (width : ws.length = 8 ∨ ws.length = 10) (i : Fin 25) :
    (shortHashState (ws.flatMap wordBytes))[i.val] = (ws ++ shortTrailer ws.length).getD i.val 0 :=
  shortHashState_words_of_le ws (by omega) i

end RCSModel.XMSS.Production
end
