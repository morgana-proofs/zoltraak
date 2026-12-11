module

public import RCSModel.Extraction.Pins
public import RCSModel.XMSS.Bindings
public import RCSModel.Recursive.Partition

/-! Full source descriptors of the five deployed recursive partition components.
Shifted row templates retain all bit gates without embedding generated JSON. -/

@[expose] public section
namespace RCSModel.Recursive.Components

open RCSModel.R1CSKeccakPermCS RCSModel.Extraction.PermCS
open RCSModel.XMSS.Production

def cursorTag : Nat := 3561891490895709010
def outputTag : Nat := 3544460954468303698
def childInputTag : Nat := 3559088801128334162

def shiftedRows (count : Nat) (template : Array BitForm) : Array (Array BitForm) :=
  Array.ofFn fun i : Fin count => template.map fun form =>
    {form with terms := form.terms.map (· + i.val)}

def singleRows : Array (Array BitForm) :=
  shiftedRows 32 #[⟨false, #[]⟩, ⟨false, #[]⟩, ⟨false, #[96]⟩] ++
  shiftedRows 32 #[⟨false, #[]⟩, ⟨false, #[]⟩, ⟨false, #[544]⟩] ++
  shiftedRows 1 #[⟨false, #[]⟩, ⟨false, #[]⟩, ⟨true, #[64, 512]⟩] ++
  shiftedRows 1 #[⟨true, #[512]⟩, ⟨false, #[64, 512]⟩, ⟨true, #[64, 65, 512, 513]⟩] ++
  shiftedRows 30 #[⟨false, #[513]⟩, ⟨false, #[65, 513]⟩, ⟨false, #[65, 66, 513, 514]⟩] ++
  shiftedRows 1 #[⟨false, #[543]⟩, ⟨false, #[95, 543]⟩, ⟨false, #[95, 543]⟩]

def childRows : Array (Array BitForm) :=
  shiftedRows 32 #[⟨false, #[]⟩, ⟨false, #[]⟩, ⟨false, #[96]⟩] ++
  shiftedRows 32 #[⟨false, #[]⟩, ⟨false, #[]⟩, ⟨false, #[800]⟩] ++
  shiftedRows 1 #[⟨false, #[]⟩, ⟨false, #[]⟩, ⟨false, #[64, 768]⟩] ++
  shiftedRows 1 #[⟨false, #[768]⟩, ⟨false, #[64, 768]⟩, ⟨true, #[64, 65, 768, 769]⟩] ++
  shiftedRows 1 #[⟨true, #[769]⟩, ⟨false, #[65, 769]⟩, ⟨true, #[65, 66, 769, 770]⟩] ++
  shiftedRows 29 #[⟨false, #[770]⟩, ⟨false, #[66, 770]⟩, ⟨false, #[66, 67, 770, 771]⟩] ++
  shiftedRows 1 #[⟨false, #[799]⟩, ⟨false, #[95, 799]⟩, ⟨false, #[95, 799]⟩] ++
  shiftedRows 32 #[⟨false, #[]⟩, ⟨false, #[]⟩, ⟨false, #[608]⟩] ++
  shiftedRows 32 #[⟨false, #[]⟩, ⟨false, #[]⟩, ⟨false, #[544]⟩] ++
  shiftedRows 1 #[⟨false, #[]⟩, ⟨false, #[]⟩, ⟨false, #[512, 576, 768]⟩] ++
  shiftedRows 31 #[⟨false, #[512, 576]⟩, ⟨false, #[512, 768]⟩, ⟨false, #[512, 513, 576, 577, 768, 769]⟩] ++
  shiftedRows 1 #[⟨false, #[543, 607]⟩, ⟨false, #[543, 799]⟩, ⟨false, #[543, 607, 799]⟩] ++
  shiftedRows 32 #[⟨false, #[]⟩, ⟨false, #[]⟩, ⟨false, #[672]⟩] ++
  shiftedRows 32 #[⟨false, #[]⟩, ⟨false, #[]⟩, ⟨false, #[32]⟩] ++
  shiftedRows 1 #[⟨false, #[]⟩, ⟨false, #[]⟩, ⟨false, #[0, 512, 640]⟩] ++
  shiftedRows 31 #[⟨false, #[0, 640]⟩, ⟨false, #[0, 512]⟩, ⟨false, #[0, 1, 512, 513, 640, 641]⟩] ++
  shiftedRows 1 #[⟨false, #[31, 671]⟩, ⟨false, #[31, 543]⟩, ⟨false, #[31, 543, 671]⟩] ++
  shiftedRows 32 #[⟨false, #[]⟩, ⟨false, #[]⟩, ⟨false, #[864]⟩] ++
  shiftedRows 1 #[⟨false, #[]⟩, ⟨false, #[]⟩, ⟨false, #[64, 640, 832]⟩] ++
  shiftedRows 31 #[⟨false, #[640, 832]⟩, ⟨false, #[64, 832]⟩, ⟨false, #[64, 65, 640, 641, 832, 833]⟩] ++
  shiftedRows 1 #[⟨false, #[671, 863]⟩, ⟨false, #[95, 863]⟩, ⟨false, #[95, 671, 863]⟩] ++
  shiftedRows 32 #[⟨false, #[]⟩, ⟨false, #[]⟩, ⟨false, #[736]⟩] ++
  shiftedRows 1 #[⟨false, #[]⟩, ⟨false, #[]⟩, ⟨true, #[704, 832]⟩] ++
  shiftedRows 1 #[⟨true, #[832]⟩, ⟨false, #[704, 832]⟩, ⟨true, #[704, 705, 832, 833]⟩] ++
  shiftedRows 30 #[⟨false, #[833]⟩, ⟨false, #[705, 833]⟩, ⟨false, #[705, 706, 833, 834]⟩] ++
  shiftedRows 1 #[⟨false, #[863]⟩, ⟨false, #[735, 863]⟩, ⟨false, #[735, 863]⟩] ++
  shiftedRows 32 #[⟨false, #[]⟩, ⟨false, #[]⟩, ⟨false, #[160]⟩] ++
  shiftedRows 32 #[⟨false, #[]⟩, ⟨false, #[]⟩, ⟨false, #[928]⟩] ++
  shiftedRows 1 #[⟨false, #[]⟩, ⟨false, #[]⟩, ⟨true, #[128, 896]⟩] ++
  shiftedRows 1 #[⟨true, #[896]⟩, ⟨false, #[128, 896]⟩, ⟨true, #[128, 129, 896, 897]⟩] ++
  shiftedRows 30 #[⟨false, #[897]⟩, ⟨false, #[129, 897]⟩, ⟨false, #[129, 130, 897, 898]⟩] ++
  shiftedRows 1 #[⟨false, #[927]⟩, ⟨false, #[159, 927]⟩, ⟨false, #[159, 927]⟩]

def root : R1cs where
  witnessWords := 140
  bitWords := 0
  boolean := #[]
  native := #[#[{}, {}, {}]]
  sends := #[#[.constant cursorTag, .witness 0, .constant 0, .constant 0,
    .witness 139, .witness 1, .witness 2, .witness 3, .witness 4],
    #[.constant outputTag, .witness 139] ++
      ((List.range 138).map fun i => .witness (1+i)).toArray]
  receives := #[#[.constant 0, .constant 0] ++
    ((List.range 139).map fun i => .witness i).toArray]

def single : R1cs where
  witnessWords := 9
  bitWords := 9
  boolean := singleRows
  native := #[]
  sends := #[#[.constant 0, .constant 3, bitRange 64 32],
    #[.constant cursorTag, .witness 0, bitRange 512 32, .witness 2,
      .witness 3, .witness 4, .witness 5, .witness 6, .witness 7]]
  receives := #[#[.constant cursorTag, .witness 0, bitRange 64 32, .witness 2,
    .witness 3, .witness 4, .witness 5, .witness 6, .witness 7]]

def done : R1cs where
  witnessWords := 6
  bitWords := 6
  boolean := #[]
  native := #[]
  sends := #[]
  receives := #[#[.constant cursorTag, .witness 0, .witness 0,
    .witness 1, .witness 1, .witness 2, .witness 3, .witness 4, .witness 5]]

def child : R1cs where
  witnessWords := 15
  bitWords := 15
  boolean := childRows
  native := #[]
  sends := #[#[.constant cursorTag, bitRange 0 32, bitRange 512 32,
      bitRange 896 32, .witness 3, .witness 4, .witness 5, .witness 6, .witness 7],
    #[.constant childInputTag, bitRange 64 32, bitRange 512 32,
      bitRange 128 32, .witness 4, .witness 5, .witness 6, .witness 7]]
  receives := #[#[.constant cursorTag, bitRange 0 32, bitRange 64 32,
    bitRange 128 32, .witness 3, .witness 4, .witness 5, .witness 6, .witness 7]]

def base : R1cs where
  witnessWords := 4
  bitWords := 4
  boolean := #[]
  native := #[]
  sends := #[]
  receives := #[#[.constant outputTag, .constant 0, .witness 0, .witness 1,
    .witness 2, .witness 3] ++ ((List.range 134).map fun i =>
      .constant (if i+6 ∈ [46,48,106,112,114] then 1 else 0)).toArray]

/-- Complete row/port identities for actual pinned recursive IDs. -/
structure CertifiedPartition (program : CheckedProgram) : Type where
  root : program.data.components[0]? = some (.r1cs root)
  single : program.data.components[1]? = some (.r1cs single)
  done : program.data.components[2]? = some (.r1cs done)
  child : program.data.components[20]? = some (.r1cs child)
  base : program.data.components[21]? = some (.r1cs base)

def certifyPartition (program : CheckedProgram) : Except String (CertifiedPartition program) := do
  if r : program.data.components[0]? = some (.r1cs root) then
    if s : program.data.components[1]? = some (.r1cs single) then
      if d : program.data.components[2]? = some (.r1cs done) then
        if c : program.data.components[20]? = some (.r1cs child) then
          if b : program.data.components[21]? = some (.r1cs base) then return ⟨r,s,d,c,b⟩
          else throw "recursive base descriptor changed"
        else throw "recursive child descriptor changed"
      else throw "recursive done descriptor changed"
    else throw "recursive single descriptor changed"
  else throw "recursive root descriptor changed"

end RCSModel.Recursive.Components
