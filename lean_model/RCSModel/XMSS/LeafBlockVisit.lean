module

public import RCSModel.XMSS.LeafStateDelivery
public import RCSModel.XMSS.WotsSequence

/-! Follow the block's ordinary calls through its formatter to the exact
full-sponge visit. Keep the source visit and both state tokens available. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.AbstractPermCS RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

def formatKind (a : Fin 8) : Fin 4 := #v[0,1,2,1,2,1,2,3][a.val]
private theorem format_id : ∀ a : Fin 8, formatterTable a = (13+(formatKind a).val).toUInt64 := by decide

private theorem out_tag : ∀ k : Fin 4, (formatter k).sends[formatOut k].getD 0 (.constant 0)=.constant 0 := by decide
private theorem out_key : ∀ k : Fin 4, (formatter k).sends[formatOut k].getD 1 (.constant 0)=.constant 18 := by decide
private theorem output_links : ∀ (k : Fin 4) (i : Fin 3),
    (formatter k).sends[formatOut k].getD (2+i.val) (.constant 0) =
      (formatter k).receives[formatIn k].getD (if i.val=0 then 4 else 1+i.val) (.constant 0) := by decide

structure LeafBlockVisit {source : CheckedProgram} (r : LeafExecution source) {entry key digest a}
    (w : WotsVisit r.cert r.trace r.width entry key digest a) where
  writer : RealVisit r.trace (formatter (formatKind a))
  sponge : RealVisit r.trace spongeFull
  sourceMsg : writer.ports.receive (formatIn (formatKind a)) = wotsFormatter r.cert.lookups w.ports
  rateMsg : sponge.ports.receive (0 : Fin 2) = writer.ports.send (formatOut (formatKind a))

theorem LeafExecution.reachedBlock {source : CheckedProgram} (r : LeafExecution source) (receipts : LeafReceipts source)
    {entry key digest a} (w : WotsVisit r.cert r.trace r.width entry key digest a) : Nonempty (LeafBlockVisit r w) := by
  have width := r.width
  let k := formatKind a
  let fm := wotsFormatter r.cert.lookups w.ports
  obtain ⟨writer,matched⟩ := reachedVisit r.valid rfl (by omega) (13+k.val) (receipts.format k)
    (formatter k) (r.cert.formatters.identity k) (by simp [formatter]) fm (w.sent _) (w.rule.callTags _)
    (w.rule.targets.1.trans (format_id a))
  let out := writer.ports.send (formatOut k)
  obtain ⟨sponge,rate⟩ := reachedVisit r.valid rfl (by omega) 18 receipts.sponge spongeFull r.cert.sponges.full
    (by decide) out (writer.sent _)
    (sent_constant (formatter k) writer.ports (writer.valid r.valid) (formatOut k) _ 0 (out_tag k))
    (sent_constant (formatter k) writer.ports (writer.valid r.valid) (formatOut k) _ 18 (out_key k))
  exact ⟨⟨writer,sponge,matched,rate⟩⟩

variable {source : CheckedProgram} {r : LeafExecution source} {entry key digest a}
  {w : WotsVisit r.cert r.trace r.width entry key digest a}

theorem LeafBlockVisit.metadata (b : LeafBlockVisit r w) (i : Fin 3) :
    b.sponge.ports.receive (0 : Fin 2) ⟨2+i.val,by have := r.width; omega⟩ =
      wotsFormatter r.cert.lookups w.ports ⟨if i.val=0 then 4 else 1+i.val,by have := r.width; split <;> omega⟩ := by
  have width := r.width
  have linked := sent_received_same (formatter (formatKind a)) b.writer.ports (b.writer.valid r.valid) (formatOut (formatKind a)) (formatIn (formatKind a))
    ⟨2+i.val,by omega⟩ ⟨if i.val=0 then 4 else 1+i.val,by split <;> omega⟩ (output_links (formatKind a) i)
  exact (congrFun b.rateMsg _).trans (linked.trans (congrFun b.sourceMsg _))

theorem LeafBlockVisit.inputToken (b : LeafBlockVisit r w) :
    (b.sponge.ports.receive (0 : Fin 2) ⟨3,by have := r.width; omega⟩).toNat =
      32*(entry ⟨2,by have := r.width; omega⟩).toNat+a.val :=
  (congrArg UInt64.toNat ((b.metadata 1).trans w.rule.formatterState.1)).trans w.cursor.token

theorem LeafBlockVisit.outputToken (b : LeafBlockVisit r w) :
    (b.sponge.ports.send (1 : Fin 2) ⟨2,by have := r.width; omega⟩).toNat =
      32*(entry ⟨2,by have := r.width; omega⟩).toNat+a.val+1 := by
  have width := r.width
  have linked := sent_received_same spongeFull b.sponge.ports (b.sponge.valid r.valid) (1 : Fin 2)
    (0 : Fin 2) ⟨2,by omega⟩ ⟨4,by omega⟩ rfl
  have step := (congrArg UInt64.toNat (linked.trans ((b.metadata 2).trans w.rule.sharedNextToken))).trans w.rule.nextToken
  rw [w.cursor.token] at step
  exact step

theorem LeafBlockVisit.stateTarget (b : LeafBlockVisit r w) :
    b.sponge.ports.send (1 : Fin 2) ⟨1,by have := r.width; omega⟩ = returnTable a :=
  (sent_received_same spongeFull b.sponge.ports (b.sponge.valid r.valid) (1 : Fin 2) (0 : Fin 2)
    ⟨1,by have := r.width; omega⟩ ⟨2,by have := r.width; omega⟩ rfl).trans ((b.metadata 0).trans w.rule.targets.2.2)

theorem LeafBlockVisit.stateTag (b : LeafBlockVisit r w) :
    b.sponge.ports.send (1 : Fin 2) ⟨0,by have := r.width; omega⟩ = leafStateTag :=
  sent_constant spongeFull b.sponge.ports (b.sponge.valid r.valid) (1 : Fin 2) _ 8386112019808603480 rfl

end RCSModel.XMSS.Production
end
