module

public import RCSModel.AbstractPermCS.Occurrences
public import RCSModel.Recursive.ComponentsSignerROM
import Mathlib.Data.List.Nodup

/-! Public signer addresses make ROM messages distinct even when signer rows
repeat. Exact bus balance therefore gives uniqueness of actual ROM receipts. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

def signerMessages {dimension} (statement : RecursiveStatement dimension) (bus : Nat) : List (Message bus) :=
  statement.signers.toList.zipIdx.map fun (row,index) => busMessage bus 2 index.toUInt64 row.toList

theorem signerMessages_nodup {dimension bus} (statement : RecursiveStatement dimension)
    (width : 2 ≤ bus) (bounded : statement.signers.size < 2^64) : (signerMessages statement bus).Nodup := by
  apply List.nodup_iff_injective_get.mpr
  intro i j equal
  have key (index : Fin (signerMessages statement bus).length) :
      ((signerMessages statement bus).get index) ⟨1,by omega⟩ = index.val.toUInt64 := by
    have indexBound : index.val < (statement.signers.toList.zipIdx.map fun row : Vector UInt64 8 × Nat =>
        busMessage bus 2 row.2.toUInt64 row.1.toList).length := by
      simpa only [signerMessages] using index.isLt
    change ((statement.signers.toList.zipIdx.map fun row : Vector UInt64 8 × Nat =>
      busMessage bus 2 row.2.toUInt64 row.1.toList)[index.val]'indexBound) ⟨1,by omega⟩ = index.val.toUInt64
    simp only [List.getElem_map,List.getElem_zipIdx,Nat.zero_add]
    rfl
  have same := (key i).symm.trans ((congrFun equal ⟨1,by omega⟩).trans (key j))
  have values := congrArg UInt64.toNat same
  have bi : i.val < statement.signers.size := by simpa [signerMessages] using i.isLt
  have bj : j.val < statement.signers.size := by simpa [signerMessages] using j.isLt
  change i.val % 2^64 = j.val % 2^64 at values
  rw [Nat.mod_eq_of_lt (lt_trans bi bounded),Nat.mod_eq_of_lt (lt_trans bj bounded)] at values
  exact Fin.ext values

theorem public_rom_filter {dimension bus} (statement : RecursiveStatement dimension) (width : 1 ≤ bus)
    (entry : UInt64) (domain : LeanVM.Protocol.Digest256) :
    (statement.boundary bus entry domain).publicSend.filter (fun message => message ⟨0,by omega⟩ = 2) =
      Multiset.ofList (signerMessages statement bus) := by
  let first := busMessage bus 0 entry (statement.publicWords domain)
  change (({first} : Multiset (Message bus))+Multiset.ofList (signerMessages statement bus)).filter _ = _
  rw [Multiset.filter_add]
  have excluded : ({first} : Multiset (Message bus)).filter (fun message => message ⟨0,by omega⟩ = 2) = 0 := by
    simp [first,busMessage]
  rw [excluded,zero_add]
  apply Multiset.filter_eq_self.mpr
  intro message member
  rw [Multiset.mem_coe] at member
  obtain ⟨row,_,same⟩ := List.mem_map.mp member
  subst message
  rfl

theorem public_rom_nodup {dimension bus} (statement : RecursiveStatement dimension)
    (width : 2 ≤ bus) (bounded : statement.signers.size < 2^64)
    (entry : UInt64) (domain : LeanVM.Protocol.Digest256) :
    ((statement.boundary bus entry domain).publicSend.filter (fun message => message ⟨0,by omega⟩ = 2)).Nodup := by
  rw [public_rom_filter statement (by omega) entry domain]
  exact signerMessages_nodup statement width bounded

theorem rom_receipts_nodup {program : CheckedProgram} (policy : ProgramRomPolicy program)
    (inputs : CertifiedMaskInputs program) (callers : CertifiedCallers program)
    {dimension} (statement : RecursiveStatement dimension)
    (wellFormed : statement.WellFormed program.data.config.bus_words)
    (domain : LeanVM.Protocol.Digest256) (entry : UInt64) (notAxis : entry ≠ 79) (notCoordinate : entry ≠ 81)
    (trace : AbstractPermCS.Trace program.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies program.toConcrete.toAbstract
      (statement.boundary program.data.config.bus_words entry domain) trace) :
    (trace.internalReceives.filter (fun message => message ⟨0,by have := wellFormed.2.2; omega⟩ = 2)).Nodup := by
  have width : 9 ≤ program.data.config.bus_words := by have := wellFormed.2.2; omega
  have noAxis := RecursiveStatement.noPublicCall (bus := program.data.config.bus_words) statement (by omega)
    entry 79 notAxis domain
  have noCoordinate := RecursiveStatement.noPublicCall (bus := program.data.config.bus_words) statement (by omega)
    entry 81 notCoordinate domain
  rw [rom_bus_exact policy inputs callers width noAxis noCoordinate trace valid rfl]
  exact public_rom_nodup statement (by omega) (lt_trans wellFormed.1 (by decide)) entry domain

/-- Distinct receipt occurrences cannot read the same parent ROM address,
even when the corresponding signer payloads themselves are identical. -/
theorem rom_address_unique {program : CheckedProgram} (policy : ProgramRomPolicy program)
    (inputs : CertifiedMaskInputs program) (callers : CertifiedCallers program)
    {dimension} (statement : RecursiveStatement dimension)
    (wellFormed : statement.WellFormed program.data.config.bus_words)
    (domain : LeanVM.Protocol.Digest256) (entry : UInt64) (notAxis : entry ≠ 79) (notCoordinate : entry ≠ 81)
    (trace : AbstractPermCS.Trace program.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies program.toConcrete.toAbstract
      (statement.boundary program.data.config.bus_words entry domain) trace)
    (a b : AbstractPermCS.ReceiveOccurrence trace)
    (tagA : a.message ⟨0,by have := wellFormed.2.2; omega⟩ = 2)
    (tagB : b.message ⟨0,by have := wellFormed.2.2; omega⟩ = 2)
    (address : a.message ⟨1,by have := wellFormed.2.2; omega⟩ = b.message ⟨1,by have := wellFormed.2.2; omega⟩) : a = b := by
  have width : 9 ≤ program.data.config.bus_words := by have := wellFormed.2.2; omega
  obtain ⟨i,rowA⟩ := rom_receive_signer policy inputs callers statement width domain entry notAxis notCoordinate
    trace valid a.1 a.2.1 a.2.2 tagA
  obtain ⟨j,rowB⟩ := rom_receive_signer policy inputs callers statement width domain entry notAxis notCoordinate
    trace valid b.1 b.2.1 b.2.2 tagB
  have fieldsA := signer_message_fields statement wellFormed i a.message rowA
  have fieldsB := signer_message_fields statement wellFormed j b.message rowB
  have sameIndex : i = j := Fin.ext (fieldsA.1.symm.trans ((congrArg UInt64.toNat address).trans fieldsB.1))
  have sameMessage : a.message = b.message := by
    exact rowA.trans (sameIndex ▸ rowB.symm)
  exact trace.filtered_receipt_unique (fun message => message ⟨0,by omega⟩ = 2)
    (rom_receipts_nodup policy inputs callers statement wellFormed domain entry notAxis notCoordinate trace valid)
    a b tagA sameMessage

end RCSModel.Recursive.Components
