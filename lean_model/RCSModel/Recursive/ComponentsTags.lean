module

public import RCSModel.Recursive.ComponentsAffine

/-! Small checked certificates that a source word cannot encode a tag. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.XMSS.Production

inductive ExcludesWord : PortWord → UInt64 → Type where
  | constant (value : Nat) (target : UInt64) (different : value.toUInt64 ≠ target) :
      ExcludesWord (.constant value) target
  | affine (bits : Array BitForm) (target : UInt64) (fits : bits.size ≤ 64)
      (bit : Fin 64) (inside : bit.val < bits.size) (value : Bool)
      (shape : bits.getD bit.val {} = ⟨value,#[]⟩)
      (different : value ≠ target.toBitVec.getLsb bit) : ExcludesWord (.affine bits) target
  | padding (bits : Array BitForm) (target : UInt64) (fits : bits.size ≤ 64)
      (bit : Fin 64) (outside : bits.size ≤ bit.val)
      (different : false ≠ target.toBitVec.getLsb bit) : ExcludesWord (.affine bits) target

def excludeWord (word : PortWord) (target : UInt64) : Except String (ExcludesWord word target) :=
  match word with
  | .constant value => do
    if different : value.toUInt64 ≠ target then return .constant value target different
    else throw "constant source word equals the excluded tag"
  | .witness _ => do throw "unrestricted witness word cannot exclude a tag"
  | .affine bits => do
    if fits : bits.size ≤ 64 then
      for bit in List.finRange 64 do
        if inside : bit.val < bits.size then
          let value := (bits.getD bit.val {}).constant
          if shape : bits.getD bit.val {} = ⟨value,#[]⟩ then
            if different : value ≠ target.toBitVec.getLsb bit then
              return .affine bits target fits bit inside value shape different
        else if different : false ≠ target.toBitVec.getLsb bit then
          return .padding bits target fits bit (by omega) different
      throw "no fixed affine output bit excludes the tag"
    else throw "affine source word exceeds 64 bits"

/-- A finite source-bit certificate excludes the tag on every Boolean frame,
including frames chosen maliciously and frames that fail unrelated gates. -/
theorem ExcludesWord.sound {word target} (checked : ExcludesWord word target)
    {wires} (frame : Frame wires) (actual : UInt64)
    (projection : evalWord word frame.toField = word_to_F128 actual) : actual ≠ target := by
  intro equal
  cases checked with
  | constant value target different =>
    have encoded : word_to_F128 value.toUInt64 = word_to_F128 actual := by
      simpa [evalWord, PortWord.linear, PortWord.affineConstant] using projection
    exact different ((word_to_F128_injective encoded).trans equal)
  | affine bits target fits bit inside value shape different =>
    have word := word_to_F128_injective ((affine_port_word bits frame fits).symm.trans projection)
    have fixed := affineWord_fixed_bit bits frame bit inside value
      ((Array.getElem_eq_getD (xs := bits) (i := bit.val) {}).trans shape)
    have image := congrArg (fun w : UInt64 => w.toBitVec.getLsb bit) (word.trans equal)
    exact different (fixed.symm.trans image)
  | padding bits target fits bit outside different =>
    have word := word_to_F128_injective ((affine_port_word bits frame fits).symm.trans projection)
    have fixed := affineWord_padding_bit bits frame bit outside
    have image := congrArg (fun w : UInt64 => w.toBitVec.getLsb bit) (word.trans equal)
    exact different (fixed.symm.trans image)

theorem received_excludes (component : R1cs)
    (ports : AbstractPermCS.Ports (Message bus) component.sends.size component.receives.size)
    (valid : (component.toConcrete bus).toAbstract.relation ports)
    (slot : Fin component.receives.size) (word : Fin bus) (target : UInt64)
    (checked : ExcludesWord ((component.receives[slot.val]).getD word.val (.constant 0)) target) :
    ports.receive slot word ≠ target := by
  obtain ⟨frame, _, _, _, received⟩ := valid
  exact checked.sound frame (ports.receive slot word) (congrFun received (slot,word))

end RCSModel.Recursive.Components
