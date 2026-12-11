module

public import RCSModel.XMSS.Bindings

/-! The four rate-block formatters, production IDs 13 through 16. -/

set_option maxRecDepth 4096
set_option maxHeartbeats 400000
@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

def leafAddressForm (i : Fin 58) : BitForm :=
  if i.val < 32 then ⟨false, #[320+i.val]⟩
  else if i.val = 55 then ⟨false, #[352]⟩
  else if i.val = 57 then ⟨true, #[]⟩ else {}

def leafAddressBits : PortWord := .affine (Array.ofFn leafAddressForm)

/-- First, carry, plain, finish, in source registry order. -/
def rateLane (kind : Fin 4) (i : Fin 17) : PortWord :=
  if kind.val = 0 then
    if i.val < 2 then .witness (3+i.val)
    else if i.val = 2 then leafAddressBits
    else if i.val = 3 then .constant 0 else .witness (3+i.val)
  else if kind.val = 1 then .witness (6+i.val)
  else if kind.val = 2 then .witness (7+i.val)
  else if i.val < 13 then .witness (6+i.val)
  else if i.val = 13 then .constant 1
  else if i.val = 16 then .constant (2^63) else .constant 0

def formatter (kind : Fin 4) : R1cs where
  witnessWords := 25
  bitWords := 25
  boolean := #[]
  native := #[]
  sends := (if kind.val = 0 then
      #[#[.constant 8386112019808603480, .constant 18, .witness 0] ++
        Array.replicate 25 (.constant 0)] else #[]) ++
    #[#[.constant 0, .constant 18, .witness 2, .witness 0, .witness 1] ++
      Array.ofFn (rateLane kind)]
  receives := #[#[.constant 0, .constant (13+kind.val)] ++
    (Array.ofFn fun i : Fin 25 => PortWord.witness i.val)]

structure CertifiedFormatters (program : CheckedProgram) : Type where
  identity : ∀ kind : Fin 4,
    program.data.components[13+kind.val]? = some (.r1cs (formatter kind))

def certifyFormatters (program : CheckedProgram) : Except String (CertifiedFormatters program) :=
  if identity : ∀ kind : Fin 4,
      program.data.components[13+kind.val]? = some (.r1cs (formatter kind)) then
    .ok ⟨identity⟩
  else .error "XMSS formatter descriptor changed"

/-- The formatter's last block inserts the two Keccak sponge padding markers. -/
theorem formatter_finish_padding (width : 22 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 1 1)
    (valid : ((formatter ⟨3, by decide⟩).toConcrete bus).toAbstract.relation ports) :
    ports.send 0 ⟨18, by omega⟩ = 1 ∧
    ports.send 0 ⟨21, by omega⟩ = (2^63 : Nat).toUInt64 := by
  constructor
  · apply sent_constant (formatter ⟨3, by decide⟩) ports valid (0 : Fin 1) ⟨18, by omega⟩ 1
    simp [formatter, rateLane, Array.getD]
  · apply sent_constant (formatter ⟨3, by decide⟩) ports valid (0 : Fin 1) ⟨21, by omega⟩ (2^63)
    simp [formatter, rateLane, Array.getD]

/-- The first formatter initializes the separately balanced sponge state to zero. -/
theorem formatter_initial_state (width : 28 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : ((formatter ⟨0, by decide⟩).toConcrete bus).toAbstract.relation ports)
    (i : Fin 25) : ports.send 0 ⟨3+i.val, by omega⟩ = 0 := by
  apply sent_constant (formatter ⟨0, by decide⟩) ports valid ⟨0, by decide⟩ _ 0
  change (formatter ⟨0, by decide⟩).sends[0].getD (3+i.val) (.constant 0) = _
  simp [formatter, Array.getD]

end RCSModel.XMSS.Production
