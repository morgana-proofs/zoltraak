module

public import RCSModel.XMSS.Bindings

/-! The production WOTS entry binds the message hash to the block-loop input. -/

set_option maxRecDepth 4096
@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

def messageHeaderForm (i : Fin 52) : BitForm :=
  if i.val < 32 then ⟨false, #[192+i.val]⟩
  else if i.val = 40 ∨ i.val = 41 ∨ i.val = 51 then ⟨true, #[]⟩ else {}

def messageHeaderBits : PortWord := .affine (Array.ofFn messageHeaderForm)

def initialTokenForm (i : Fin 37) : BitForm :=
  if i.val < 5 then {} else ⟨false, #[i.val-5]⟩

def initialTokenBits : PortWord := .affine (Array.ofFn initialTokenForm)

def wotsEntry : R1cs where
  witnessWords := 14
  bitWords := 14
  boolean := Array.ofFn fun i : Fin 64 =>
    zeroRow (if i.val < 32 then 32+i.val else 192+i.val)
  native := #[]
  sends := #[
    #[.constant 0, .constant 17, .witness 1, .witness 2, messageHeaderBits,
      .witness 4, .witness 5, .witness 6, .witness 7, .witness 8, .witness 9,
      .witness 10, .witness 11],
    #[.constant 0, .constant 9, initialTokenBits, .witness 1, .witness 2,
      bitRange 192 32, .witness 10, .witness 11, .constant 0, .constant 0,
      .witness 12, .witness 13]]
  receives := #[#[.constant 0, .constant 8, bitRange 0 32, .witness 1, .witness 2,
    bitRange 192 32, .witness 4, .witness 5, .witness 6, .witness 7, .witness 12, .witness 13]]

structure CertifiedWotsEntry (program : CheckedProgram) : Type where
  identity : program.data.components[8]? = some (.r1cs wotsEntry)

def certifyWotsEntry (program : CheckedProgram) : Except String (CertifiedWotsEntry program) :=
  if identity : program.data.components[8]? = some (.r1cs wotsEntry) then .ok ⟨identity⟩
  else .error "XMSS wots entry descriptor changed"

/-- The message digest's two words enter the block loop unchanged. -/
theorem wotsEntry_digest_link (width : 13 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : (wotsEntry.toConcrete bus).toAbstract.relation ports) :
    ports.send 0 ⟨11, by omega⟩ = ports.send 1 ⟨6, by omega⟩ ∧
    ports.send 0 ⟨12, by omega⟩ = ports.send 1 ⟨7, by omega⟩ := by
  exact ⟨sent_sent_same wotsEntry ports valid ⟨0, by decide⟩ ⟨1, by decide⟩ _ _ rfl,
    sent_sent_same wotsEntry ports valid ⟨0, by decide⟩ ⟨1, by decide⟩ _ _ rfl⟩

/-- The running checksum and pending endpoint start at zero. -/
theorem wotsEntry_initial_values (width : 10 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : (wotsEntry.toConcrete bus).toAbstract.relation ports) :
    ports.send 1 ⟨8, by omega⟩ = 0 ∧ ports.send 1 ⟨9, by omega⟩ = 0 := by
  exact ⟨sent_constant wotsEntry ports valid ⟨1, by decide⟩ _ 0 rfl,
    sent_constant wotsEntry ports valid ⟨1, by decide⟩ _ 0 rfl⟩

end RCSModel.XMSS.Production
