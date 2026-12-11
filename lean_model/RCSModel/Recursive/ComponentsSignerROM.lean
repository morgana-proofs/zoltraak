module

public import RCSModel.Recursive.ComponentsROM
public import RCSModel.Extraction.Pins
import Mathlib.Data.List.Enum

/-! Authentication of public signer rows from actual aggregate receipts. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

theorem busMessage_payload {bus} (tag key : UInt64) (payload : List UInt64)
    (width : 2+payload.length ≤ bus) (i : Fin payload.length) :
    busMessage bus tag key payload ⟨2+i.val,by omega⟩ = payload[i.val] := by
  change ([tag,key]++payload).getD (2+i.val) 0 = payload[i.val]
  rw [show 2+i.val = (i.val+1)+1 by omega]
  simp only [List.cons_append,List.nil_append,List.getD_cons_succ]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.isLt,Option.getD_some]

/-- The ROM address and all eight signer words are authenticated. The natural
address equality uses the statement bound and cannot wrap modulo 2^64. -/
theorem signer_message_fields {dimension bus} (statement : RecursiveStatement dimension)
    (wellFormed : statement.WellFormed bus) (i : Fin statement.signers.size)
    (message : Message bus)
    (same : message = busMessage bus 2 i.val.toUInt64 statement.signers[i].toList) :
    (message ⟨1,by have := wellFormed.2.2; omega⟩).toNat = i.val ∧
      ∀ j : Fin 8, message ⟨2+j.val,by have := wellFormed.2.2; omega⟩ = statement.signers[i][j] := by
  subst message
  constructor
  · change i.val.toUInt64.toNat = i.val
    change i.val % 2^64 = i.val
    exact Nat.mod_eq_of_lt (lt_trans i.isLt (lt_trans wellFormed.1 (by decide)))
  · intro j
    have fits : 2+(statement.signers[i].toList).length ≤ bus := by
      simpa only [Vector.length_toList] using wellFormed.2.2
    exact busMessage_payload 2 i.val.toUInt64 _ fits ⟨j.val,by simpa only [Vector.length_toList] using j.isLt⟩

theorem RecursiveStatement.rom_member_signer {dimension bus} (statement : RecursiveStatement dimension)
    (width : 1 ≤ bus) (entry : UInt64) (domain : LeanVM.Protocol.Digest256)
    (message : Message bus) (member : message ∈ (statement.boundary bus entry domain).publicSend)
    (tag : message ⟨0,by omega⟩ = 2) :
    ∃ i : Fin statement.signers.size,
      message = busMessage bus 2 i.val.toUInt64 (statement.signers[i].toList) := by
  change message ∈ Multiset.ofList (_ :: _) at member
  rw [Multiset.mem_coe] at member
  rcases List.mem_cons.mp member with same | other
  · subst message
    have impossible : (0 : UInt64) = 2 := tag
    exact False.elim ((by decide : (0 : UInt64) ≠ 2) impossible)
  · have indexed : ∃ row ∈ statement.signers.toList.zipIdx,
        busMessage bus 2 row.2.toUInt64 row.1.toList = message := List.mem_map.mp other
    obtain ⟨i,bound,same⟩ := List.exists_mem_zipIdx'.mp indexed
    refine ⟨⟨i,by simpa only [Array.length_toList] using bound⟩,?_⟩
    simpa only [Array.getElem_toList, Fin.getElem_fin] using same.symm

theorem rom_receive_signer {program : CheckedProgram} (policy : ProgramRomPolicy program)
    (inputs : CertifiedMaskInputs program) (callers : CertifiedCallers program)
    {dimension} (statement : RecursiveStatement dimension)
    (width : 9 ≤ program.data.config.bus_words) (domain : LeanVM.Protocol.Digest256)
    (entry : UInt64) (notAxis : entry ≠ 79) (notCoordinate : entry ≠ 81)
    (trace : AbstractPermCS.Trace program.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies program.toConcrete.toAbstract
      (statement.boundary program.data.config.bus_words entry domain) trace)
    (id : Fin program.toConcrete.n_components) (visit : Fin (trace.n_cmp_inst id))
    (input : Fin (program.toConcrete.toAbstract id).n_receive)
    (tag : (trace.ports id visit).receive input ⟨0,by omega⟩ = 2) :
    ∃ i : Fin statement.signers.size,
      (trace.ports id visit).receive input =
        busMessage program.data.config.bus_words 2 i.val.toUInt64 (statement.signers[i].toList) := by
  have noAxis := RecursiveStatement.noPublicCall (bus := program.data.config.bus_words)
    statement (by omega) entry 79 notAxis domain
  have noCoordinate := RecursiveStatement.noPublicCall (bus := program.data.config.bus_words)
    statement (by omega) entry 81 notCoordinate domain
  have member := rom_receive_public policy inputs callers width noAxis noCoordinate trace valid id visit input tag
  exact RecursiveStatement.rom_member_signer statement (by omega) entry domain _ member tag

/-- The artifact-bound aggregate application's real public input authenticates
all signer-ROM reads in its trace; no flag or traversal premise is supplied. -/
theorem aggregate_rom_receive_signer {text : String} (application : BoundApplication text aggregatePin)
    (policy : ProgramRomPolicy application.binding.parsed)
    (inputs : CertifiedMaskInputs application.binding.parsed) (callers : CertifiedCallers application.binding.parsed)
    (data : RecursiveStatement aggregatePin.tensorDimension)
    (wellFormed : data.WellFormed application.binding.parsed.data.config.bus_words)
    (trace : AbstractPermCS.Trace application.binding.program.toAbstract)
    (valid : AbstractPermCS.Satisfies application.binding.program.toAbstract (application.publicBoundary data) trace)
    (id : Fin application.binding.program.n_components) (visit : Fin (trace.n_cmp_inst id))
    (input : Fin (application.binding.program.toAbstract id).n_receive)
    (tag : (trace.ports id visit).receive input ⟨0,by have := wellFormed.2.2; omega⟩ = 2) :
    ∃ i : Fin data.signers.size, (trace.ports id visit).receive input =
      busMessage application.binding.parsed.data.config.bus_words 2 i.val.toUInt64 (data.signers[i].toList) := by
  exact rom_receive_signer policy inputs callers data (by have := wellFormed.2.2; omega)
    aggregatePin.nativeProgramId aggregatePin.entry.toUInt64 (by decide) (by decide) trace valid id visit input tag

end RCSModel.Recursive.Components
