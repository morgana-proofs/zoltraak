module

public import RCSModel.XMSS.SignerDispatch
public import RCSModel.AbstractPermCS.KeyMultiplicity

/-! Each signer address can authorize only one verification dispatcher,
including when two public rows contain exactly the same key and message. -/

@[expose] public section
namespace RCSModel.XMSS

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

theorem signerAddresses_nodup (width : 2 ≤ bus) (claims : List Claim)
    (bound : claims.length ≤ 2^64) :
    ((signerRows bus claims).map (fun msg ↦ msg ⟨1,by omega⟩)).Nodup := by
  apply List.nodup_iff_injective_get.mpr
  intro i j equal
  have addr (k : Fin ((signerRows bus claims).map (fun msg ↦ msg ⟨1,by omega⟩)).length) :
      (((signerRows bus claims).map (fun msg ↦ msg ⟨1,by omega⟩)).get k) = k.val.toUInt64 := by
    change ((signerRows bus claims).map (fun msg ↦ msg ⟨1,by omega⟩))[k.val]'k.isLt = _
    simp only [signerRows,List.getElem_map,List.getElem_zipIdx,Nat.zero_add]
    rfl
  have same := congrArg UInt64.toNat ((addr i).symm.trans (equal.trans (addr j)))
  have small (k : Fin ((signerRows bus claims).map (fun msg ↦ msg ⟨1,by omega⟩)).length) :
      k.val < 2^64 := lt_of_lt_of_le (by simpa only [signerRows,List.length_map,List.length_zipIdx] using k.isLt) bound
  change i.val % 2^64 = j.val % 2^64 at same
  rw [Nat.mod_eq_of_lt (small i),Nat.mod_eq_of_lt (small j)] at same
  exact Fin.ext same

theorem signer_address_unique {source : CheckedProgram} (rom : SignerROM source)
    (width : 2 ≤ source.data.config.bus_words) (claims : List Claim) (bound : claims.length ≤ 2^64)
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract (boundary source claims) trace)
    (a b : AbstractPermCS.ReceiveOccurrence trace)
    (ha : a.message ⟨0,by omega⟩=2) (hb : b.message ⟨0,by omega⟩=2)
    (address : a.message ⟨1,by omega⟩ = b.message ⟨1,by omega⟩) : a=b := by
  let addressOf := fun msg : Message source.data.config.bus_words ↦ msg ⟨1,by omega⟩
  let row := fun msg : Message source.data.config.bus_words ↦ msg ⟨0,by omega⟩=2
  let k := addressOf a.message
  have nd : ((Multiset.ofList (signerRows _ claims)).map addressOf).Nodup := by
    exact signerAddresses_nodup width claims bound
  have count := Multiset.nodup_iff_count_le_one.mp nd k
  rw [Multiset.count_map,← Multiset.countP_eq_card_filter,← trace_signerRows rom (by omega) claims trace valid,
    Multiset.countP_filter] at count
  apply trace.receive_key_unique (fun msg => k = addressOf msg ∧ row msg) count a b ⟨rfl,ha⟩ ⟨address,hb⟩

end RCSModel.XMSS
end
