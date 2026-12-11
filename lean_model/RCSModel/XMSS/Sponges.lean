module

public import RCSModel.XMSS.Bindings

/-! The two production sponge adapters, separated from the exceptional permutation. -/

set_option maxRecDepth 8192
@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

def shortAddressForms := Array.ofFn fun i : Fin 63 =>
  if i.val < 38 then ⟨false, #[128+i.val]⟩
  else if 56 ≤ i.val then ⟨false, #[110+i.val]⟩ else ({} : BitForm)

def shortOrdinalForms := Array.ofFn fun i : Fin 64 =>
  if i.val < 6 then ⟨false, #[173+i.val, 320+i.val]⟩
  else (⟨false, #[320+i.val]⟩ : BitForm)

def shortAddressBits : PortWord := .affine shortAddressForms
def shortOrdinalBits : PortWord := .affine shortOrdinalForms

def shortLane (i : Fin 25) : PortWord :=
  if i.val < 2 then .witness i.val
  else if i.val = 2 then shortAddressBits
  else if i.val = 6 then shortOrdinalBits
  else if 4 ≤ i.val ∧ i.val < 10 then .witness (i.val-1)
  else if i.val = 10 then .affine #[⟨false, #[179]⟩]
  else if i.val = 16 then .constant (2^63)
  else .constant 0

def spongeShort : R1cs where
  witnessWords := 34
  bitWords := 34
  boolean := #[]
  native := #[]
  sends := #[#[.constant 0, .constant 19] ++ Array.ofFn shortLane ++
    (Array.ofFn fun i : Fin 25 => PortWord.witness (9+i.val))]
  receives := #[#[.constant 0, .constant 17] ++
    (Array.ofFn fun i : Fin 11 => PortWord.witness i.val)]

def xorWords (left right : Nat) : PortWord := .affine <|
  Array.ofFn fun i : Fin 64 => (⟨false, #[64*left+i.val, 64*right+i.val]⟩ : BitForm)

def fullLane (i : Fin 25) : PortWord :=
  if i.val < 17 then xorWords (3+i.val) (20+i.val) else .witness (20+i.val)

def spongeFull : R1cs where
  witnessWords := 70
  bitWords := 70
  boolean := #[]
  native := #[]
  sends := #[#[.constant 0, .constant 19] ++ Array.ofFn fullLane ++
      (Array.ofFn fun i : Fin 25 => PortWord.witness (45+i.val)),
    #[.constant 8386112019808603480, .witness 0, .witness 2] ++
      (Array.ofFn fun i : Fin 25 => PortWord.witness (45+i.val))]
  receives := #[#[.constant 0, .constant 18] ++
      (Array.ofFn fun i : Fin 20 => PortWord.witness i.val),
    #[.constant 8386112019808603480, .constant 18, .witness 1] ++
      (Array.ofFn fun i : Fin 25 => PortWord.witness (20+i.val))]

structure CertifiedSponges (program : CheckedProgram) : Type where
  short : program.data.components[17]? = some (.r1cs spongeShort)
  full : program.data.components[18]? = some (.r1cs spongeFull)
  permutation : program.data.components[19]? = some .keccak

def certifySponges (program : CheckedProgram) : Except String (CertifiedSponges program) := do
  if short : program.data.components[17]? = some (.r1cs spongeShort) then
    if full : program.data.components[18]? = some (.r1cs spongeFull) then
      if permutation : program.data.components[19]? = some .keccak then
        return ⟨short, full, permutation⟩
      else throw "XMSS keccak component changed"
    else throw "XMSS sponge_full descriptor changed"
  else throw "XMSS sponge_short descriptor changed"

/-- The optimized short-hash adapter always invokes the exceptional permutation. -/
theorem spongeShort_target (width : 2 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 1 1)
    (valid : (spongeShort.toConcrete bus).toAbstract.relation ports) :
    ports.send 0 ⟨0, by omega⟩ = 0 ∧ ports.send 0 ⟨1, by omega⟩ = 19 := by
  exact ⟨sent_constant spongeShort ports valid ⟨0, by decide⟩ _ 0 rfl,
    sent_constant spongeShort ports valid ⟨0, by decide⟩ _ 19 rfl⟩

/-- The short-hash result is the first two words of the actual permutation output. -/
theorem spongeShort_output (width : 29 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 1 1)
    (valid : (spongeShort.toConcrete bus).toAbstract.relation ports) :
    ports.send 0 ⟨27, by omega⟩ = ports.receive 0 ⟨11, by omega⟩ ∧
    ports.send 0 ⟨28, by omega⟩ = ports.receive 0 ⟨12, by omega⟩ := by
  exact ⟨sent_received_same spongeShort ports valid ⟨0, by decide⟩ ⟨0, by decide⟩ _ _ rfl,
    sent_received_same spongeShort ports valid ⟨0, by decide⟩ ⟨0, by decide⟩ _ _ rfl⟩

/-- The short-hash adapter sets the final sponge padding bit in rate lane sixteen. -/
theorem spongeShort_final_padding (width : 19 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 1 1)
    (valid : (spongeShort.toConcrete bus).toAbstract.relation ports) :
    ports.send 0 ⟨18, by omega⟩ = (2^63 : Nat).toUInt64 :=
  sent_constant spongeShort ports valid ⟨0, by decide⟩ _ (2^63) rfl

end RCSModel.XMSS.Production
