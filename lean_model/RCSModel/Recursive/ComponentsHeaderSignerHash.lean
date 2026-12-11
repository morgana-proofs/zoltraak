module

public import RCSModel.Recursive.ComponentsHeaderDigest
public import RCSModel.Recursive.ComponentsHeaderEdges
public import RCSModel.XMSS.ChainReceipts

/-! An authenticated public signer word reaches a real header sponge visit
and one exceptional Keccak permutation in the accepting aggregate trace. -/
@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production LeanVM.Semantics

theorem IntakeExecution.signer_hash_word {source dimension} (run : IntakeExecution source dimension)
    (cursors : CertifiedHeaderCursors source) (blocks : CertifiedHeaderBlock source)
    (sponges : CertifiedSponges source) (callees : ChainCallees source)
    (a : AbstractPermCS.Ports (Message source.data.config.bus_words)
      run.checked.start.component.sends.size run.checked.start.component.receives.size)
    (ha : (run.checked.start.component.toConcrete source.data.config.bus_words).toAbstract.relation a)
    (actualA : TraceReceived run.trace (a.receive run.checked.input.slot))
    (fits : 52 ≤ source.data.config.bus_words) (j : Nat)
    (inChild : j < (a.send run.checked.publicData.slot ⟨2,by omega⟩).toNat) (k : Fin 8) :
    ∃ (parent : Fin run.statement.signers.size) (lane : Fin 17)
      (p : AbstractPermCS.Ports (Message source.data.config.bus_words) 2 18)
      (last : Bool) (state : KeccakState),
      parent.val = (a.receive run.checked.input.slot ⟨1,by omega⟩).toNat+j ∧
      TraceReceived run.trace (p.receive (blockWordSlot lane)) ∧ TraceSent run.trace (p.send 1) ∧
      p.receive (blockWordSlot lane) ⟨1,by omega⟩ = a.receive run.checked.input.slot ⟨3,by omega⟩ ∧
      p.receive (blockWordSlot lane) ⟨2,by omega⟩ = rowCursor j.toUInt64 (1+k.val) ∧
      p.receive (blockWordSlot lane) ⟨4,by omega⟩ = run.statement.signers[parent][k] ∧
      (∀ i : Fin 25, state[i.val] = appliedLane (fun t ↦ p.receive 0 ⟨4+t.val,by omega⟩)
        (fun t ↦ p.receive (blockWordSlot t) ⟨4,by omega⟩) last i) ∧
      ∀ i : Fin 25, p.send 1 ⟨4+i.val,by omega⟩ =
        if i.val<4 ∨ last=false then (keccakF1600 state)[i.val] else 0 := by
  obtain ⟨parent,address,m,sent,tag,ordinal,index,signer⟩ := run.authenticated_segment a ha actualA j inChild
  obtain ⟨head,validHead,receipt,_,words⟩ := header_row_of_send cursors.header (by omega) run.trace run.valid rfl m sent tag
  let word : Fin 9 := ⟨1+k.val,by omega⟩
  let edge := head.send (cursors.header.word word).slot
  have serial := header_row_serialization cursors.header (by omega) head validHead
  obtain ⟨_,_,_,starts,_,_⟩ := header_row_edges cursors (by omega) head validHead
  have tagged : edge ⟨0,by omega⟩ = headerWordTag.toUInt64 :=
    (cursors.header.word word).sent_constant (component := cursors.header.source.component) head validHead _ _ rfl
  obtain ⟨lane,p,validBlock,matched,outputs,inputs⟩ :=
    header_block_of_word blocks (by omega) run.trace run.valid rfl edge (words word) tagged
  have perm := keccakCall_of_send sponges callees run.trace run.valid rfl fits (p.send 0) (outputs 0)
    (sent_constant headerBlock p validBlock (0 : Fin 2) _ 0 (by
      simp [headerBlock,Array.getD_eq_getD_getElem?,Array.getElem?_append]))
    (sent_constant headerBlock p validBlock (0 : Fin 2) _ 19 (by
      simp [headerBlock,Array.getD_eq_getD_getElem?,Array.getElem?_append]))
  obtain ⟨last,state,_,absorb,digest⟩ := header_block_digest fits p validBlock perm
  refine ⟨parent,lane,p,last,state,address,inputs _,outputs _,?_,?_,?_,absorb,digest⟩
  · exact (congrFun matched _).trans ((serial.2.2.1 word).trans ((congrFun receipt _).trans ordinal))
  · have rid : head.receive cursors.header.input.slot ⟨2,by omega⟩ = j.toUInt64 := by
      rw [receipt,← index]
      exact UInt64.ofNat_toNat.symm
    exact (congrFun matched _).trans ((starts word).trans (congrArg (rowCursor · (1+k.val)) rid))
  · exact (congrFun matched _).trans ((serial.2.1 k).trans ((congrFun receipt _).trans (signer k)))

end RCSModel.Recursive.Components
