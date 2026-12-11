module

public import Common.Codec
public import RCSModel.XMSS.Statement
public import RCSModel.XMSS.ShortChain

/-! Read the public key's pinned root and public parameter from the Rust signer's
eight-word ROM row. Both codecs put the least significant byte first. -/

@[expose] public section
namespace RCSModel.XMSS

open HashSig LeanVM.Protocol.KeccakHash

theorem wordBytes_ofLittleEndian {bytes : List UInt8} (size : bytes.length=8) :
    wordBytes (UInt64.ofBitVec (ofLittleEndianBytes 8 bytes)) = bytes := by
  have encode (w : UInt64) : wordBytes w = littleEndianBytes 8 w.toBitVec := by
    apply List.ext_getElem (by simp [wordBytes,littleEndianBytes])
    intro i hi _
    have bound : i<8 := by simpa [wordBytes] using hi
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro j inside
    interval_cases i <;> interval_cases j <;> simp [wordBytes,littleEndianBytes]
  rw [encode,UInt64.toBitVec_ofBitVec,littleEndianBytes_ofLittleEndianBytes size]

private theorem pairWords (bytes : List UInt8) (size : bytes.length=16) :
    ofLittleEndianBytes 8 (bytes.drop 8) ++ ofLittleEndianBytes 8 (bytes.take 8) =
      ofLittleEndianBytes 16 bytes := by
  let low := UInt64.ofBitVec (ofLittleEndianBytes 8 (bytes.take 8))
  let high := UInt64.ofBitVec (ofLittleEndianBytes 8 (bytes.drop 8))
  change (high.toBitVec ++ low.toBitVec : BitVec 128) = ofLittleEndianBytes 16 bytes
  have packed := Production.split128_bytes low high
  rw [show wordBytes low = bytes.take 8 from wordBytes_ofLittleEndian (by simp [size]),
      show wordBytes high = bytes.drop 8 from wordBytes_ofLittleEndian (by simp [size]),List.take_append_drop] at packed
  exact (ofLittleEndianBytes_littleEndianBytes 16 _).symm.trans (congrArg (ofLittleEndianBytes 16) packed)

theorem Claim.words_root (claim : Claim) :
    (claim.words[1]).toBitVec ++ (claim.words[0]).toBitVec = claim.publicKey.fields.root := by
  have root := pairWords (claim.publicKey.bytes.toList.take 16) (by simp)
  simpa [Claim.words,LeanXmss.PublicKey.fields,List.drop_take,List.take_take] using root

theorem Claim.words_parameter (claim : Claim) :
    (claim.words[3]).toBitVec ++ (claim.words[2]).toBitVec = claim.publicKey.fields.parameter := by
  have parameter := pairWords (claim.publicKey.bytes.toList.drop 16) (by simp)
  have last : (claim.publicKey.bytes.toList.drop 24).take 8 = claim.publicKey.bytes.toList.drop 24 :=
    List.take_of_length_le (by simp)
  simpa [Claim.words,LeanXmss.PublicKey.fields,List.drop_drop,last] using parameter

theorem Claim.words_message (claim : Claim) :
    [claim.words[4],claim.words[5],claim.words[6],claim.words[7]].flatMap wordBytes = claim.message.bytes.toList := by
  let bytes := claim.message.bytes.toList
  have size : bytes.length=32 := by simp [bytes]
  have chunk (offset : Nat) (bound : offset ≤ 24) :
      wordBytes (UInt64.ofBitVec (ofLittleEndianBytes 8 ((bytes.drop offset).take 8))) =
        (bytes.drop offset).take 8 := by
    apply wordBytes_ofLittleEndian
    simp [size]; omega
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  change wordBytes (UInt64.ofBitVec (ofLittleEndianBytes 8 ((bytes.drop 0).take 8))) ++
    (wordBytes (UInt64.ofBitVec (ofLittleEndianBytes 8 ((bytes.drop 8).take 8))) ++
    (wordBytes (UInt64.ofBitVec (ofLittleEndianBytes 8 ((bytes.drop 16).take 8))) ++
     wordBytes (UInt64.ofBitVec (ofLittleEndianBytes 8 ((bytes.drop 24).take 8))))) = bytes
  rw [chunk 0 (by decide),chunk 8 (by decide),chunk 16 (by decide),chunk 24 (by decide)]
  have last : (bytes.drop 24).take 8 = bytes.drop 24 := List.take_of_length_le (by simp [size])
  rw [last,List.drop_zero]
  have endPair := List.take_append_drop 8 (bytes.drop 16)
  have midPair := List.take_append_drop 8 (bytes.drop 8)
  simp only [List.drop_drop] at endPair midPair
  rw [endPair,midPair,List.take_append_drop]

end RCSModel.XMSS
end
