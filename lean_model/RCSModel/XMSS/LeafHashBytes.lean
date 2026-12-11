module

public import RCSModel.XMSS.LeafRate
public import RCSModel.XMSS.WordBlocks

/-! The pinned XMSS leaf hash has seven full rate blocks and thirteen
un-padded words in its last block. Each symbolic endpoint becomes two words. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open HashSig LeanVM.Protocol.KeccakHash LeanVM.Semantics
open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

variable {source : CheckedProgram} {r : LeafExecution source} {entry first key digest}
  (s : WotsSequence r.cert r.trace r.width entry first key digest)

def WotsSequence.rateWords (a : Fin 8) : List UInt64 :=
  (Vector.ofFn (leafWord a)).toList.map s.rateValue

theorem WotsSequence.hashInput :
    LeanXmss.thInput (messageDigestAt entry 3 (by have := r.width; omega))
      (LeanXmss.hashDomainFields (.leaf key)) (digestsPayload s.formatterEndpoints) =
      (leafFields.map s.rateValue).flatMap wordBytes := by
  have width := r.width
  have payload (i : LeanXmss.ChainIndex) : littleEndianBytes 16 (s.formatterEndpoints i) =
      wordBytes (s.endpointWord i 0) ++ wordBytes (s.endpointWord i 1) := by
    rw [← s.endpoint_halves]
    exact split128_bytes _ _
  simp only [LeanXmss.thInput,hasherInput,messageDigestAt,split128_bytes,address_bytes,
    digestsPayload,List.ofFn_eq_map,List.flatMap_map,leafFields,List.map_append,List.flatMap_append,
    List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_flatMap,
    List.flatMap_assoc,List.append_assoc,WotsSequence.rateValue,evalLeafWord]
  repeat first | apply congrArg (List.append _)
  change ((List.finRange LeanXmss.chainCount).map s.formatterEndpoints).flatMap (littleEndianBytes 16) = _
  exact (List.flatMap_map s.formatterEndpoints (fun d : Digest => littleEndianBytes 16 d)
    (List.finRange LeanXmss.chainCount)).trans
      (congrArg (fun f => (List.finRange LeanXmss.chainCount).flatMap f) (funext payload))

theorem WotsSequence.leafHashRate :
    LeanXmss.Verification.leafHash (m := Id) keccakF1600 (messageDigestAt entry 3 (by have := r.width; omega))
      key s.formatterEndpoints =
      let previous := (List.finRange 7).foldl (fun state a => absorbRateWords state (s.rateWords a.castSucc))
        (Vector.replicate 25 0)
      let last := absorbRateWords previous (s.rateWords 7)
      last[1].toBitVec ++ last[0].toBitVec := by
  let blocks := leafWholeBlocks.map (Vector.map s.rateValue)
  let tail := leafLastData.map s.rateValue
  have tailSize : tail.length=13 := by simp [tail,leafLastData]
  have encode : LeanXmss.thInput (messageDigestAt entry 3 (by have := r.width; omega)) (LeanXmss.hashDomainFields (.leaf key))
      (digestsPayload s.formatterEndpoints)=blocksBytes blocks tail := by
    rw [s.hashInput,← leafBlocks_fields]
    simp [blocksBytes,blocks,tail,List.flatMap_map,List.map_flatMap,Vector.toList_map]
  have padded : tail ++ shortTrailer tail.length = s.rateWords 7 := by
    rw [WotsSequence.rateWords,leafLast_layout,tailSize]
    simp [tail,shortTrailer,WotsSequence.rateValue,evalLeafWord,List.replicate_succ]
  have result := th_word_stream _ _ _ blocks tail (by omega) encode
  rw [padded] at result
  simpa only [LeanXmss.Verification.leafHash,LeanXmss.Verification.tweakableHash,blocks,leafWholeBlocks,List.foldl_map,Vector.toList_map,WotsSequence.rateWords,Function.comp_apply] using result

end RCSModel.XMSS.Production
end
