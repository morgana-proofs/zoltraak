module

public import RCSModel.XMSS.Bindings

/-! Shared local rule for the three nonterminal chain components, IDs 4, 5, 6. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS

def chainHeaderForm (i : Fin 51) : BitForm :=
  if i.val < 32 then ⟨false, #[128+i.val]⟩
  else if i.val = 37 then ⟨false, #[160]⟩
  else if i.val = 38 then ⟨true, #[]⟩
  else if 43 ≤ i.val ∧ i.val < 45 then ⟨false, #[167+(i.val-43)]⟩
  else if 45 ≤ i.val then ⟨false, #[161+(i.val-45)]⟩
  else {}

def chainHeaderBits : PortWord := .affine (Array.ofFn chainHeaderForm)

def nextChainForm (position : Fin 3) (i : Fin (if position.val = 0 then 40 else 41)) : BitForm :=
  if i.val < 39 then ⟨false, #[128+i.val]⟩
  else ⟨(BitVec.ofNat 2 (position.val+1)).getLsbD (i.val-39), #[]⟩

def nextChainContext (position : Fin 3) : PortWord := .affine (Array.ofFn (nextChainForm position))

def chainStep (position : Fin 3) : R1cs where
  witnessWords := 9
  bitWords := 9
  boolean := (Array.ofFn fun i : Fin 23 => zeroRow (169+i.val)) ++
    #[zeroRow 167 ((BitVec.ofNat 2 position.val).getLsbD 0),
      zeroRow 168 ((BitVec.ofNat 2 position.val).getLsbD 1)]
  native := #[]
  sends := #[
    #[.constant 0, .constant 17, .witness 0, .witness 1, chainHeaderBits,
      .witness 3, .witness 4, .constant 0, .constant 0, .constant 1, .constant 0,
      .witness 5, .witness 6],
    #[.constant 0, .constant (5+position.val), .witness 0, .witness 1,
      nextChainContext position, .witness 5, .witness 6, .witness 7, .witness 8]]
  receives := #[#[.constant 0, .constant (4+position.val), .witness 0, .witness 1,
    bitRange 128 41, .witness 3, .witness 4, .witness 7, .witness 8]]

structure CertifiedChains (program : CheckedProgram) : Type where
  identity : ∀ position : Fin 3,
    program.data.components[4+position.val]? = some (.r1cs (chainStep position))

def certifyChains (program : CheckedProgram) : Except String (CertifiedChains program) :=
  if identity : ∀ position : Fin 3,
      program.data.components[4+position.val]? = some (.r1cs (chainStep position)) then
    .ok ⟨identity⟩
  else .error "XMSS chain-step descriptor changed"

/-- Position bits are constrained to the position represented by the callee ID. -/
theorem chainStep_position (position : Fin 3) (frame : Fin 576 → ZMod 2)
    (holds : ((chainStep position).toConcrete bus).boolean.Holds frame) :
    frame ⟨167, by simp⟩ = (if (BitVec.ofNat 2 position.val).getLsbD 0 then 1 else 0) ∧
    frame ⟨168, by simp⟩ = (if (BitVec.ofNat 2 position.val).getLsbD 1 then 1 else 0) := by
  constructor
  · exact zeroRow_sound (chainStep position) ⟨23, by simp [chainStep]⟩ ⟨167, by simp [chainStep]⟩
      ((BitVec.ofNat 2 position.val).getLsbD 0) rfl frame holds
  · exact zeroRow_sound (chainStep position) ⟨24, by simp [chainStep]⟩ ⟨168, by simp [chainStep]⟩
      ((BitVec.ofNat 2 position.val).getLsbD 1) rfl frame holds

/-- The hash result is the next chain call's input, never unconstrained advice. -/
theorem chainStep_hash_link (position : Fin 3) (width : 13 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : ((chainStep position).toConcrete bus).toAbstract.relation ports) :
    ports.send 0 ⟨11, by omega⟩ = ports.send 1 ⟨5, by omega⟩ ∧
    ports.send 0 ⟨12, by omega⟩ = ports.send 1 ⟨6, by omega⟩ := by
  exact ⟨sent_sent_same (chainStep position) ports valid ⟨0, by simp [chainStep]⟩ ⟨1, by simp [chainStep]⟩ _ _ rfl,
    sent_sent_same (chainStep position) ports valid ⟨0, by simp [chainStep]⟩ ⟨1, by simp [chainStep]⟩ _ _ rfl⟩

/-- A step returns exactly the digest returned by its recursive child. -/
theorem chainStep_return_link (position : Fin 3) (width : 9 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : ((chainStep position).toConcrete bus).toAbstract.relation ports) :
    ports.send 1 ⟨7, by omega⟩ = ports.receive 0 ⟨7, by omega⟩ ∧
    ports.send 1 ⟨8, by omega⟩ = ports.receive 0 ⟨8, by omega⟩ := by
  exact ⟨sent_received_same (chainStep position) ports valid ⟨1, by simp [chainStep]⟩ ⟨0, by simp [chainStep]⟩ _ _ rfl,
    sent_received_same (chainStep position) ports valid ⟨1, by simp [chainStep]⟩ ⟨0, by simp [chainStep]⟩ _ _ rfl⟩

end RCSModel.XMSS.Production
