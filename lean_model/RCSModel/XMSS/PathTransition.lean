module

public import RCSModel.XMSS.PathHashCoordinates

/-! One reached path step, including the child address, return binding and
scheme-level hash needed to induct to the root. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

structure PathContext (fits : 5 ≤ bus) (key : LeanXmss.LeafIndex) (level : Nat)
    (input : Message bus) : Prop where
  height : (input ⟨4,by omega⟩).toNat / 2^33 = level
  index : (input ⟨4,by omega⟩).toNat % 2^32 = key.val / 2^level
  single : (input ⟨4,by omega⟩).toBitVec[32] = false

structure PathTransition (fits : 52 ≤ bus) (key : LeanXmss.LeafIndex) (level : Nat)
    (input next : Message bus) : Prop where
  context : PathContext (by omega) key (level+1) next
  tag : next ⟨0,by omega⟩ = 0
  target : next ⟨1,by omega⟩ = if level+1=32 then 12 else 11
  parameter : messageDigestAt next 2 (by omega) = messageDigestAt input 2 (by omega)
  root : messageDigestAt next 7 (by omega) = messageDigestAt input 7 (by omega)
  parent : ∃ sibling, messageDigestAt next 5 (by omega) =
    parentDigest (messageDigestAt input 2 (by omega)) key level (messageDigestAt input 5 (by omega)) sibling

theorem pathStep_transition {source : CheckedProgram} (cert : CertifiedSubset source)
    (callees : ChainCallees source) (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    {statement : AbstractPermCS.Statement (Message source.data.config.bus_words)}
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract statement trace)
    (boundary : statement.publicReceive=0) (fits : 52 ≤ source.data.config.bus_words)
    (p : AbstractPermCS.Ports (Message source.data.config.bus_words) 2 1)
    (path : ((pathStep cert.path.rows).toConcrete source.data.config.bus_words).toAbstract.relation p)
    (sent : TraceSent trace (p.send 0)) (key : LeanXmss.LeafIndex) (level : Nat)
    (ctx : PathContext (by omega) key level (p.receive 0)) :
    PathTransition fits key level (p.receive 0) (p.send 1) := by
  let cmp := pathStep cert.path.rows
  have rule := pathStep_sound cert.path (by omega) p path
  obtain ⟨sibling,lev,_,bound,next,hash⟩ :=
    pathStep_hash cert callees trace valid boundary fits p path sent ctx.single
  have height : (p.send 1 ⟨4,by omega⟩).toNat / 2^33 = level+1 := rule.progress.symm.trans (congrArg (·+1) ctx.height)
  have index := rule.index.trans (pathIndex_right _ _ _ ctx.index)
  have sameLevel : lev.toNat = level+1 := by
    have wire := congrArg (fun w : BitVec 64 ↦ w.toNat / 2^33) next
    exact ((advanced_level _ lev bound).symm.trans wire.symm).trans height
  have single : (p.send 1 ⟨4,by omega⟩).toBitVec[32] = false := by
    rw [next,advanced_single_layer,ctx.single]
  refine ⟨⟨height,index,single⟩,sent_constant cmp p path (1 : Fin 2) ⟨0,by omega⟩ 0 (by simp [cmp,pathStep,Array.getD]),
    ?_,?_,?_,?_⟩
  · have last := pathStep_terminal_iff cert.path (by omega) p path
    rw [height] at last
    split
    · exact last.mpr (by assumption)
    · rename_i more
      have options : (p.send 1 ⟨1,by omega⟩)=12 ∨ (p.send 1 ⟨1,by omega⟩)=11 := by
        rw [rule.nextTarget]
        split <;> simp
      exact options.resolve_left (fun terminal ↦ more (last.mp terminal))
  · apply congrArg₂ (fun (hi lo : UInt64) ↦ hi.toBitVec ++ lo.toBitVec)
    · exact sent_received_same cmp p path (1 : Fin 2) (0 : Fin 1) ⟨3,by omega⟩ ⟨3,by omega⟩ (by simp [cmp,pathStep,Array.getD])
    · exact sent_received_same cmp p path (1 : Fin 2) (0 : Fin 1) ⟨2,by omega⟩ ⟨2,by omega⟩ (by simp [cmp,pathStep,Array.getD])
  · exact congrArg₂ (fun (hi lo : UInt64) ↦ hi.toBitVec ++ lo.toBitVec) rule.rootResult.2 rule.rootResult.1
  · refine ⟨sibling,?_⟩
    rw [sameLevel,pathIndex_node _ _ _ ctx.index,pathIndex_side _ _ _ ctx.index] at hash
    exact hash

end RCSModel.XMSS.Production
end
