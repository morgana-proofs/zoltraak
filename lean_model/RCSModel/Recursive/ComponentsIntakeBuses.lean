module

public import RCSModel.Recursive.ComponentsSenders
public import RCSModel.Recursive.ComponentsIntakeDescriptions

/-! Actual sender/receiver locations of child-intake control and public data. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

structure CertifiedIntakeBuses (program : CheckedProgram) : Type where
  rowsSend : ProgramSenderPolicy program rowsTag.toUInt64 [(30,14),(31,1)]
  rowsReceive : ProgramReceiverPolicy program rowsTag.toUInt64 [(30,1),(31,0)]
  childSend : ProgramSenderPolicy program childInputTag.toUInt64 [(20,1)]
  rowSend : ProgramSenderPolicy program publicRowTag.toUInt64 [(31,0)]
  publicSend : ProgramSenderPolicy program childPublicTag.toUInt64 [(30,26)]

def certifyIntakeBuses (program : CheckedProgram) : Except String (CertifiedIntakeBuses program) := do
  return ⟨← checkProgramSenders program rowsTag.toUInt64 [(30,14),(31,1)],
    ← checkProgramReceivers program rowsTag.toUInt64 [(30,1),(31,0)],
    ← checkProgramSenders program childInputTag.toUInt64 [(20,1)],
    ← checkProgramSenders program publicRowTag.toUInt64 [(31,0)],
    ← checkProgramSenders program childPublicTag.toUInt64 [(30,26)]⟩

theorem RecursiveStatement.noPublicTag {dimension bus} (statement : RecursiveStatement dimension)
    (width : 1 ≤ bus) (entry : UInt64) (domain : LeanVM.Protocol.Digest256)
    (tag : UInt64) (notEntry : tag ≠ 0) (notRom : tag ≠ 2) :
    ∀ message ∈ (statement.boundary bus entry domain).publicSend, message ⟨0,by omega⟩ ≠ tag := by
  intro message member tagged
  change message ∈ Multiset.ofList (_ :: _) at member
  rw [Multiset.mem_coe] at member
  rcases List.mem_cons.mp member with same | other
  · subst message
    exact notEntry tagged.symm
  · obtain ⟨row,_,same⟩ := List.mem_map.mp other
    subst message
    exact notRom tagged.symm

end RCSModel.Recursive.Components
