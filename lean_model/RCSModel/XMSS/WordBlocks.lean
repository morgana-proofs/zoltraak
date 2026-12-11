module

public import RCSModel.XMSS.ShortBlockWords

/-! Word-block interpretation of multi-block XMSS hashes. The final partial
block receives the pinned byte-level Keccak padding. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open HashSig LeanVM.Semantics LeanVM.Protocol.KeccakHash

def absorbRateWords (state : KeccakState) (block : List UInt64) : KeccakState :=
  keccakF1600 <| Vector.ofFn fun i : Fin 25 => if i.val < 17 then
    state[i.val] ^^^ block.getD i.val 0 else state[i.val]

theorem absorb_words (state : KeccakState) (ws : List UInt64) (size : ws.length = 17) :
    absorbBlockWith (m := Id) keccakF1600 state (ws.flatMap wordBytes) = absorbRateWords state ws := by
  apply congrArg keccakF1600
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  have lane : Keccak.lane state i = state[i] := by simp [Keccak.lane,Array.getD,hi]
  rw [lane]
  split
  · rename_i rateLane
    have inside : i<ws.length := by omega
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem inside]
    simp only [Option.getD_some]
    rw [show littleEndianLane (ws.flatMap wordBytes) i=ws[i] from by
      simpa only [List.append_nil] using littleEndianLane_words_append ws [] i inside]
  · rfl

def blocksBytes (blocks : List (Vector UInt64 17)) (tail : List UInt64) : List UInt8 :=
  (blocks.flatMap Vector.toList ++ tail).flatMap wordBytes

theorem blocksBytes_cons (b : Vector UInt64 17) (bs : List (Vector UInt64 17)) (tail : List UInt64) :
    blocksBytes (b::bs) tail = b.toList.flatMap wordBytes ++ blocksBytes bs tail := by
  simp [blocksBytes,List.flatMap_append]

theorem absorb_word_stream (s : KeccakState) (bs : List (Vector UInt64 17)) (tail : List UInt64)
    (size : tail.length ≤ 15) :
    absorbWith (m := Id) keccakF1600 bs.length s (blocksBytes bs tail) =
      absorbRateWords (bs.foldl (fun state block => absorbRateWords state block.toList) s)
        (tail ++ shortTrailer tail.length) := by
  induction bs generalizing s with
  | nil =>
    change absorbBlockWith (m := Id) keccakF1600 s (padBlock (tail.flatMap wordBytes)) = _
    rw [shortPadWords_of_le tail size]
    exact absorb_words s _ (by simp [shortTrailer]; omega)
  | cons b bs ih =>
    rw [blocksBytes_cons]
    simp only [List.length_cons,absorbWith,List.foldl_cons]
    have len : (b.toList.flatMap wordBytes).length=rate := by rw [flatMap_wordBytes_length,Vector.length_toList]; rfl
    rw [← len,List.take_left,List.drop_left,absorb_words s _ b.length_toList]
    exact ih _

theorem th_word_stream (pp : PublicParameter) (address : LeanXmss.TweakFields) (payload : HashInput)
    (blocks : List (Vector UInt64 17)) (tail : List UInt64) (size : tail.length ≤ 15)
    (encoded : LeanXmss.thInput pp address payload=blocksBytes blocks tail) :
    LeanXmss.th (m := Id) keccakF1600 pp address payload =
      let s := absorbRateWords (blocks.foldl (fun state block => absorbRateWords state block.toList)
        (Vector.replicate 25 0)) (tail ++ shortTrailer tail.length)
      s[1].toBitVec ++ s[0].toBitVec := by
  rw [th_finalState]
  dsimp only
  rw [encoded]
  have count : (blocksBytes blocks tail).length=rate*blocks.length+8*tail.length := by
    clear encoded
    induction blocks with
    | nil => simpa only [blocksBytes,List.flatMap_nil,List.nil_append,List.length_nil,Nat.mul_zero,Nat.zero_add] using flatMap_wordBytes_length tail
    | cons b bs ih =>
      rw [blocksBytes_cons,List.length_append,flatMap_wordBytes_length,Vector.length_toList,ih,List.length_cons]
      unfold rate
      omega
  have full : (blocksBytes blocks tail).length/rate=blocks.length := by rw [count]; unfold rate; omega
  rw [full,absorb_word_stream _ _ _ size]

end RCSModel.XMSS.Production
end
