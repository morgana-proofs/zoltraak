module

public import RCSModel.XMSS.WordMasks
public import RCSModel.XMSS.SliceOps

/-! Exact production path-loop ports and its meaningful nonlinear row slices. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS RCSModel.Recursive.Components

def pathHeaderForms : Fin 40 → BitForm := fun i =>
  if i.val < 31 then ⟨false,#[129+i.val]⟩
  else if 32 ≤ i.val ∧ i.val < 37 then ⟨false,#[544+i.val]⟩
  else if i.val = 37 then ⟨false,#[160,581]⟩
  else if i.val = 38 ∨ i.val = 39 then ⟨true,#[]⟩ else {}

def pathContextForms : Fin 39 → BitForm := fun i =>
  if i.val < 31 then ⟨false,#[129+i.val]⟩
  else if i.val = 32 then ⟨false,#[160]⟩
  else if 33 ≤ i.val then ⟨false,#[543+i.val]⟩ else {}

def pathTargetForms : Array BitForm :=
  #[⟨true,#[581]⟩,⟨true,#[581]⟩,⟨false,#[581]⟩,⟨true,#[]⟩]

def pathStep (rows : Array (Array BitForm)) : R1cs where
  witnessWords := 15
  bitWords := 15
  boolean := rows
  native := #[]
  sends := #[
    #[.constant 0,.constant 17,.witness 0,.witness 1,.affine (Array.ofFn pathHeaderForms),
      xorWords 3 7,xorWords 4 8,xorWords 5 7,xorWords 6 8,.constant 1,.constant 0,.witness 10,.witness 11],
    #[.constant 0,.affine pathTargetForms,.witness 0,.witness 1,.affine (Array.ofFn pathContextForms),
      .witness 10,.witness 11,.witness 12,.witness 13]]
  receives := #[#[.constant 0,.constant 11,.witness 0,.witness 1,bitRange 128 38,
    .witness 3,.witness 4,.witness 12,.witness 13]]

/-- Exhaustive row classes, including the selector's otherwise invisible temporaries. -/
def pathCanonicalRow (row : Nat) : Array BitForm :=
  if row < 26 then zeroRow (166+row)
  else if inside : row < 90 then maskRow 128 192 320 448 ⟨row-26,by omega⟩
  else if inside : row < 154 then maskRow 128 256 384 512 ⟨row-90,by omega⟩
  else if row < 186 then zeroRow (454+row)
  else if inside : row < 219 then
    addRow 32 (wordBitForm 161 5) (constantBitForm 1) (wordBitForm 576 32) ⟨row-186,by omega⟩
  else if row < 245 then zeroRow (363+row)
  else if row = 245 then #[{},⟨true,#[581]⟩,{}]
  else if row = 246 then #[⟨true,#[]⟩,⟨true,#[581]⟩,⟨false,#[896]⟩]
  else if row = 247 then #[⟨false,#[896]⟩,⟨false,#[581]⟩,{}]
  else if row = 248 then #[⟨false,#[896]⟩,⟨true,#[581]⟩,⟨false,#[897]⟩]
  else if row = 249 then #[⟨false,#[897]⟩,⟨false,#[581]⟩,{}]
  else if row = 250 then #[⟨true,#[]⟩,⟨false,#[581]⟩,⟨false,#[898]⟩]
  else if row = 251 then #[⟨false,#[898]⟩,⟨false,#[581]⟩,⟨false,#[899]⟩]
  else if row = 252 then #[⟨false,#[899]⟩,⟨true,#[581]⟩,{}]
  else #[⟨false,#[898]⟩,⟨true,#[581]⟩,{}]

structure CertifiedPathStep (program : CheckedProgram) : Type where
  rows : Array (Array BitForm)
  identity : program.data.components[11]? = some (.r1cs (pathStep rows))
  lowMask : MaskSlice (pathStep rows) 128 192 320 448
  highMask : MaskSlice (pathStep rows) 128 256 384 512
  level : AddSlice (pathStep rows) 32 (wordBitForm 161 5) (constantBitForm 1) (wordBitForm 576 32)
  contextRange : ZeroSlice (pathStep rows) 166 26
  levelRange : ZeroSlice (pathStep rows) 582 26
  rowCount : rows.size = 254
  allRows : ∀ row : Fin rows.size, sameRow rows[row.val] (pathCanonicalRow row.val) = true

def certifyPathStep (program : CheckedProgram) : Except String (CertifiedPathStep program) := do
  let source ← sourceComponent program 11
  let rows := source.component.boolean
  if identity : program.data.components[11]? = some (.r1cs (pathStep rows)) then
    if rowCount : rows.size = 254 then
      if allRows : ∀ row : Fin rows.size, sameRow rows[row.val] (pathCanonicalRow row.val) = true then
        return ⟨rows,identity,
          ← checkMaskSlice (pathStep rows) 26 128 192 320 448,
          ← checkMaskSlice (pathStep rows) 90 128 256 384 512,
          ← checkAddSlice (pathStep rows) 186 32 (wordBitForm 161 5) (constantBitForm 1) (wordBitForm 576 32),
          ← checkZeroSlice (pathStep rows) 0 166 26, ← checkZeroSlice (pathStep rows) 219 582 26,
          rowCount,allRows⟩
      else throw "XMSS path-loop row classification changed"
    else throw "XMSS path-loop row count changed"
  else throw "XMSS path-loop port/frame layout changed"

/-- The root returned by the next path call is the current call's claimed root. -/
theorem pathStep_return_link {rows} (width : 9 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : ((pathStep rows).toConcrete bus).toAbstract.relation ports) :
    ports.send 1 ⟨7,by omega⟩ = ports.receive 0 ⟨7,by omega⟩ ∧
    ports.send 1 ⟨8,by omega⟩ = ports.receive 0 ⟨8,by omega⟩ := by
  exact ⟨sent_received_same (pathStep rows) ports valid ⟨1,by simp [pathStep]⟩ ⟨0,by simp [pathStep]⟩ _ _ rfl,
    sent_received_same (pathStep rows) ports valid ⟨1,by simp [pathStep]⟩ ⟨0,by simp [pathStep]⟩ _ _ rfl⟩

/-- The short node hash's result is exactly the next path call's digest input. -/
theorem pathStep_hash_link {rows} (width : 13 ≤ bus)
    (ports : AbstractPermCS.Ports (Message bus) 2 1)
    (valid : ((pathStep rows).toConcrete bus).toAbstract.relation ports) :
    ports.send 0 ⟨11,by omega⟩ = ports.send 1 ⟨5,by omega⟩ ∧
    ports.send 0 ⟨12,by omega⟩ = ports.send 1 ⟨6,by omega⟩ := by
  constructor
  · apply sent_sent_same (pathStep rows) ports valid (0 : Fin 2) (1 : Fin 2) ⟨11,by omega⟩ ⟨5,by omega⟩
    simp [pathStep]
  · apply sent_sent_same (pathStep rows) ports valid (0 : Fin 2) (1 : Fin 2) ⟨12,by omega⟩ ⟨6,by omega⟩
    simp [pathStep]


end RCSModel.XMSS.Production
