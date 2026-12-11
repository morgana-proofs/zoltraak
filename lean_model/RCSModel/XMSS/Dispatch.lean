module

public import RCSModel.XMSS.Bindings

/-! The public-ROM → WOTS → authentication-path dispatcher, source component 3. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

def verifyDispatcher : R1cs where
  witnessWords := 12
  bitWords := 12
  boolean := Array.ofFn fun i : Fin 32 => zeroRow (608+i.val)
  native := #[]
  sends := #[
    #[.constant 0, .constant 8, .witness 0, .witness 3, .witness 4, bitRange 576 32,
      .witness 5, .witness 6, .witness 7, .witness 8, .witness 10, .witness 11],
    #[.constant 0, .constant 11, .witness 3, .witness 4, bitRange 576 32,
      .witness 10, .witness 11, .witness 1, .witness 2]]
  receives := #[#[.constant 0, .constant 3, .witness 0],
    #[.constant 2, .witness 0, .witness 1, .witness 2, .witness 3,
      .witness 4, .witness 5, .witness 6, .witness 7, .witness 8]]

structure CertifiedDispatch (program : CheckedProgram) : Type where
  identity : program.data.components[3]? = some (.r1cs verifyDispatcher)

def certifyDispatch (program : CheckedProgram) : Except String (CertifiedDispatch program) :=
  if identity : program.data.components[3]? = some (.r1cs verifyDispatcher) then
    .ok ⟨identity⟩
  else .error "XMSS verify dispatcher descriptor changed"

/-- The advised leaf index is constrained to 32 bits. -/
theorem verifyDispatcher_index_bound (frame : Fin 768 → ZMod 2)
    (holds : (verifyDispatcher.toConcrete bus).boolean.Holds frame) (i : Fin 32) :
    frame ⟨608+i.val, by omega⟩ = 0 := by
  apply zeroRow_sound verifyDispatcher i ⟨608+i.val, by change 608+i.val < 768; omega⟩ false _ frame holds
  change verifyDispatcher.boolean[i.val] = _
  simp [verifyDispatcher]

/-- The ROM row is public (tag two), and the two child calls target WOTS and path. -/
theorem verifyDispatcher_targets (width : 2 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 2)
    (valid : (verifyDispatcher.toConcrete bus).toAbstract.relation ports) :
    ports.receive 1 ⟨0, by omega⟩ = 2 ∧
    ports.send 0 ⟨1, by omega⟩ = 8 ∧ ports.send 1 ⟨1, by omega⟩ = 11 := by
  exact ⟨received_constant verifyDispatcher ports valid ⟨1, by decide⟩ _ 2 rfl,
    sent_constant verifyDispatcher ports valid ⟨0, by decide⟩ _ 8 rfl,
    sent_constant verifyDispatcher ports valid ⟨1, by decide⟩ _ 11 rfl⟩

/-- WOTS's returned leaf is exactly the leaf passed to the path checker. -/
theorem verifyDispatcher_leaf_link (width : 12 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 2)
    (valid : (verifyDispatcher.toConcrete bus).toAbstract.relation ports) :
    ports.send 0 ⟨10, by omega⟩ = ports.send 1 ⟨5, by omega⟩ ∧
    ports.send 0 ⟨11, by omega⟩ = ports.send 1 ⟨6, by omega⟩ := by
  exact ⟨sent_sent_same verifyDispatcher ports valid ⟨0, by decide⟩ ⟨1, by decide⟩ _ _ rfl,
    sent_sent_same verifyDispatcher ports valid ⟨0, by decide⟩ ⟨1, by decide⟩ _ _ rfl⟩

/-- The path call's asserted output root comes from the public-ROM row. -/
theorem verifyDispatcher_root_link (width : 9 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 2)
    (valid : (verifyDispatcher.toConcrete bus).toAbstract.relation ports) :
    ports.send 1 ⟨7, by omega⟩ = ports.receive 1 ⟨2, by omega⟩ ∧
    ports.send 1 ⟨8, by omega⟩ = ports.receive 1 ⟨3, by omega⟩ := by
  exact ⟨sent_received_same verifyDispatcher ports valid ⟨1, by decide⟩ ⟨1, by decide⟩ _ _ rfl,
    sent_received_same verifyDispatcher ports valid ⟨1, by decide⟩ ⟨1, by decide⟩ _ _ rfl⟩

end RCSModel.XMSS.Production
