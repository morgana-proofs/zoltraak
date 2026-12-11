module

public import RCSModel.XMSS.Specification
public import RCSModel.Extraction.RecursiveStatement
public import RCSModel.Recursive.ComponentsROM

/-! The external statement of standalone single-layer XMSS. Rust supplies the
signer count to the entry and one read-once row per public key/message pair.
No component in the extracted program can fabricate another signer row. -/

@[expose] public section
namespace RCSModel.XMSS

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

/-- Four little-endian words of the public key followed by four of the message,
in the order of `xmss_dsl::Claim::words`. -/
def Claim.words (claim : Claim) : Vector UInt64 8 :=
  Vector.ofFn fun i ↦
    let bytes := if i.val < 4 then claim.publicKey.bytes.toList else claim.message.bytes.toList
    UInt64.ofBitVec (HashSig.ofLittleEndianBytes 8 ((bytes.drop (8*(i.val%4))).take 8))

def signerRows (bus : Nat) (claims : List Claim) : List (Message bus) :=
  claims.zipIdx.map fun (c,i) ↦ busMessage bus 2 i.toUInt64 c.words.toList

def boundary (source : CheckedProgram) (claims : List Claim) :
    AbstractPermCS.Statement (Message source.data.config.bus_words) where
  publicSend := Multiset.ofList (busMessage source.data.config.bus_words 0 source.data.entry.toUInt64
    [claims.length.toUInt64] :: signerRows source.data.config.bus_words claims)
  publicReceive := 0

structure SignerROM (source : CheckedProgram) where
  descriptors : ProgramRomPolicy source
  count : source.data.components.size = 20
  entry : source.data.entry.toUInt64 = 0
  receives : ProgramReceiverPolicy source 2 [(3,1)]

def checkSignerROM (source : CheckedProgram) : Except String (SignerROM source) := do
  if count : source.data.components.size = 20 then
    if entry : source.data.entry.toUInt64 = 0 then
      return ⟨← checkProgramRomPolicy source,count,entry,← checkProgramReceivers source 2 [(3,1)]⟩
    else throw "XMSS public entry changed"
  else throw "XMSS component registry changed"

theorem signerRows_tag {bus : Nat} (width : 1 ≤ bus) (claims : List Claim) {m : Message bus}
    (present : m ∈ signerRows bus claims) : m ⟨0,by omega⟩ = 2 := by
  obtain ⟨⟨claim,address⟩,_,rfl⟩ := List.mem_map.mp present
  rfl

/-- Exact multiplicity of public signer reads, including disconnected visits. -/
theorem trace_signerRows {source : CheckedProgram} (policy : SignerROM source)
    (width : 1 ≤ source.data.config.bus_words) (claims : List Claim)
    (trace : AbstractPermCS.Trace source.toConcrete.toAbstract)
    (valid : AbstractPermCS.Satisfies source.toConcrete.toAbstract (boundary source claims) trace) :
    trace.internalReceives.filter (fun msg ↦ msg ⟨0,by omega⟩=2) =
      Multiset.ofList (signerRows source.data.config.bus_words claims) := by
  have exactBus := valid.readOnly_bus (fun msg ↦ msg ⟨0,by omega⟩=2) (by
    intro id visit slot
    have small : id.val < 20 := by
      have size : id.val < source.data.components.size := id.isLt
      simpa only [policy.count] using size
    rcases policy.descriptors.classify width id (trace.ports id visit) (valid.1 id visit) slot with safe | a | b
    · exact safe
    · omega
    · omega) (by simp [boundary])
  rw [exactBus]
  let first := busMessage source.data.config.bus_words 0 source.data.entry.toUInt64 [claims.length.toUInt64]
  change Multiset.filter _ (first ::ₘ Multiset.ofList (signerRows _ claims)) = _
  have notRom : first ⟨0,by omega⟩ ≠ 2 := by change (0 : UInt64) ≠ 2; decide
  simp only [Multiset.filter_cons,notRom,↓reduceIte,zero_add]
  apply Multiset.filter_eq_self.mpr
  intro m member
  exact signerRows_tag width claims (Multiset.mem_coe.mp member)

end RCSModel.XMSS
end
