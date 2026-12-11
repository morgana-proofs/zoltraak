module

public import RCSModel.XMSS.SpongePermutation
public import RCSModel.XMSS.Specification

/-! Byte-level interpretation of the single-block sponge used by the chain, message,
and Merkle-node calls. The parameter, address, padding and digest order come from the
pinned `LeanXmss.th` definition. -/
@[expose] public section
namespace RCSModel.XMSS.Production

open HashSig LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open RCSModel.R1CSKeccakPermCS

/-- Initial Keccak state for a byte string shorter than the 136-byte rate. -/
def shortHashState (input : List UInt8) : KeccakState := Vector.ofFn fun i ↦
  if i.val < 17 then littleEndianLane (padBlock input) i.val else 0

private theorem lane_get (state : KeccakState) (i : Fin 25) :
    Keccak.lane state i.val = state[i.val] := by
  simp [Keccak.lane, Array.getD, i.isLt]

private theorem digest_lanes (s : KeccakState) :
    #v[Keccak.lane s 0, Keccak.lane s 1, Keccak.lane s 2, Keccak.lane s 3] =
      #v[s[0],s[1],s[2],s[3]] := by
  exact congrArg₂ (fun a b ↦ #v[a,b,Keccak.lane s 2,Keccak.lane s 3])
    (lane_get s 0) (lane_get s 1) |>.trans <|
    congrArg₂ (fun c d ↦ #v[s[0],s[1],c,d]) (lane_get s 2) (lane_get s 3)

theorem shortHash_digest (input : List UInt8) (short : input.length < rate) :
    keccak256 input = let s := keccakF1600 (shortHashState input)
      #v[s[0],s[1],s[2],s[3]] := by
  have empty : input.length / rate = 0 := Nat.div_eq_of_lt short
  have lanes : (Vector.ofFn fun i : Fin 25 ↦
      if i.val < 17 then Keccak.lane (Vector.replicate 25 0) i.val ^^^
        littleEndianLane (padBlock input) i.val else Keccak.lane (Vector.replicate 25 0) i.val) =
      shortHashState input := by
    ext i hi
    simp [shortHashState, lane_get _ (⟨i,hi⟩ : Fin 25)]
  unfold keccak256 keccak256With
  simp only [empty, absorbWith, absorbBlockWith, lanes, Id.run, pure, Bind.bind]
  exact digest_lanes _

private theorem readWord (w : UInt64) (rest : Nat) :
    (wordBytes w).foldr (fun b acc ↦ b.toNat + 256*acc) rest = w.toNat + 2^64 * rest := by
  have hw := w.toNat_lt
  simp only [wordBytes, List.range, List.range.loop, List.map_cons, List.map_nil, List.foldr_cons,
    List.foldr_nil, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  norm_num at hw ⊢
  omega

private theorem firstTwo (a b c d : UInt64) :
    truncateHash (ofLittleEndianBytes 32 (digestBytes #v[a,b,c,d])) = b.toBitVec ++ a.toBitVec := by
  have bytes : digestBytes #v[a,b,c,d] = wordBytes a ++ (wordBytes b ++ (wordBytes c ++ wordBytes d)) := by
    simp [digestBytes]
  apply BitVec.eq_of_toNat_eq
  rw [bytes]
  simp only [truncateHash, ofLittleEndianBytes, List.foldr_append, readWord,
    BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_zero]
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  change _ = b.toNat <<< 64 ||| a.toNat
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by simpa using ha)]
  simp only [Nat.shiftLeft_eq, digestBits]
  omega

/-- The scheme truncates the final Keccak state after all blocks of an
arbitrary length input. The first state lane is the low half of the digest. -/
theorem th_finalState (pp : PublicParameter) (address : LeanXmss.TweakFields) (payload : HashInput) :
    LeanXmss.th (m := Id) keccakF1600 pp address payload =
      let data := LeanXmss.thInput pp address payload
      let state : KeccakState := absorbWith (m := Id) keccakF1600 (data.length/rate) (Vector.replicate 25 0) data
      state[1].toBitVec ++ state[0].toBitVec := by
  let data := LeanXmss.thInput pp address payload
  let state : KeccakState := absorbWith (m := Id) keccakF1600 (data.length/rate) (Vector.replicate 25 0) data
  change truncateHash (ofLittleEndianBytes 32 (digestBytes #v[
    Keccak.lane state 0, Keccak.lane state 1, Keccak.lane state 2, Keccak.lane state 3])) = _
  rw [digest_lanes]
  exact firstTwo _ _ _ _

/-- The pinned scheme truncates to the first two 64-bit lanes, low lane first. -/
theorem th_oneBlock (pp : PublicParameter) (address : LeanXmss.TweakFields)
    (payload : HashInput) (short : (LeanXmss.thInput pp address payload).length < rate) :
    LeanXmss.th (m := Id) keccakF1600 pp address payload =
      let s := keccakF1600 (shortHashState (LeanXmss.thInput pp address payload))
      s[1].toBitVec ++ s[0].toBitVec := by
  let input := LeanXmss.thInput pp address payload
  change truncateHash (ofLittleEndianBytes 32 (digestBytes (keccak256 input))) = _
  rw [shortHash_digest input short]
  exact firstTwo _ _ _ _

/-- The receipt of the short-sponge component yields the scheme digest whenever its
25 input lanes encode that address and payload. This hypothesis is lane-wise so each
caller can discharge it directly from its affine ports. -/
theorem spongeShort_th (fits : 52 ≤ bus) (ports : AbstractPermCS.Ports (R1CSKeccakPermCS.Message bus) 1 1)
    (valid : (spongeShort.toConcrete bus).toAbstract.relation ports)
    (child : KeccakCall fits (ports.send 0)) (pp : PublicParameter) (address : LeanXmss.TweakFields)
    (payload : HashInput) (short : (LeanXmss.thInput pp address payload).length < rate)
    (inputs : ∀ i : Fin 25, ports.send 0 ⟨2+i.val,by omega⟩ =
      (shortHashState (LeanXmss.thInput pp address payload))[i.val]) :
    (ports.receive 0 ⟨12,by omega⟩).toBitVec ++ (ports.receive 0 ⟨11,by omega⟩).toBitVec =
      LeanXmss.th (m := Id) keccakF1600 pp address payload := by
  obtain ⟨s,lanes,lo,hi⟩ := spongeShort_permutation fits ports valid child
  have eq : s = shortHashState (LeanXmss.thInput pp address payload) := by
    ext i hi
    exact (lanes ⟨i,hi⟩).symm.trans (inputs ⟨i,hi⟩)
  rw [lo,hi,eq,th_oneBlock pp address payload short]

end RCSModel.XMSS.Production
end
