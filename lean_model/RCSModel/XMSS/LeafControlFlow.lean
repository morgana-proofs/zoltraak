module

public import RCSModel.XMSS.LocalPorts
public import RCSModel.XMSS.PathRule
public import RCSModel.XMSS.WotsBlockRule

/-! Exact producers of ordinary WOTS leaf calls, after using the constraints
on the two runtime-computed target words. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.AbstractPermCS RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

def actualOrigins (id : Nat) : List (Nat × Nat) :=
  fixedOrigins id ++ (if id=9 ∨ id=10 then [(9,10)] else
      if 13 ≤ id ∧ id ≤ 16 then [(9,9)] else [])

private theorem format_locations : ∀ (i j : Fin 8), leafCallees[i].toUInt64=formatterTable j →
    (9,9) ∈ actualOrigins leafCallees[i] := by decide

private theorem next_locations : ∀ (i j : Fin 8), leafCallees[i].toUInt64=successorTable j →
    (9,10) ∈ actualOrigins leafCallees[i] := by decide

private theorem not_path : ∀ i : Fin 8, leafCallees[i].toUInt64 ≠ 11 ∧ leafCallees[i].toUInt64 ≠ 12 := by decide

theorem leaf_call_origins {source : CheckedProgram} (cert : CertifiedSubset source) (origins : LeafOrigins source)
    (width : 27 ≤ source.data.config.bus_words) {trace : Trace source.toConcrete.toAbstract} {statement}
    (valid : Satisfies source.toConcrete.toAbstract statement trace) (i : Fin 8) (o : SendOccurrence trace)
    (tag : o.message ⟨0,by omega⟩=0) (key : o.message ⟨1,by omega⟩=leafCallees[i].toUInt64) :
    (o.1.val,o.2.2.val) ∈ actualOrigins leafCallees[i] := by
  have loc := (origins i).allowed (by omega) valid o tag key
  rcases List.mem_append.mp loc with fixed | dynamic
  · exact List.mem_append_left _ fixed
  · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at dynamic
    rcases dynamic with ⟨id,slot⟩ | ⟨id,slot⟩ | ⟨id,slot⟩
    · let l := cert.lookups
      obtain ⟨p⟩ := actualLocalSend valid o l.decoder.source.component
        ⟨9,by rw [l.sends]; decide⟩ (by simpa only [id] using l.decoder.source.identity) slot
      obtain ⟨a,d,rule⟩ := wotsBlock_sound l cert.routing cert.direct width p.ports p.valid
      have target := key.symm.trans ((congrFun p.sent _).symm.trans rule.targets.1)
      rw [id,slot]
      exact format_locations i a target
    · let l := cert.lookups
      obtain ⟨p⟩ := actualLocalSend valid o l.decoder.source.component
        ⟨10,by rw [l.sends]; decide⟩ (by simpa only [id] using l.decoder.source.identity) slot
      obtain ⟨a,d,rule⟩ := wotsBlock_sound l cert.routing cert.direct width p.ports p.valid
      have target := key.symm.trans ((congrFun p.sent _).symm.trans rule.targets.2.1)
      rw [id,slot]
      exact next_locations i a target
    · obtain ⟨p⟩ := actualLocalSend valid o (pathStep cert.path.rows) (1 : Fin 2)
        (by simpa only [id] using cert.path.identity) slot
      have rule := pathStep_sound cert.path (by omega) p.ports p.valid
      have target := key.symm.trans ((congrFun p.sent _).symm.trans rule.nextTarget)
      split at target
      · exact False.elim ((not_path i).2 target)
      · exact False.elim ((not_path i).1 target)

end RCSModel.XMSS.Production
end
