module

public import RCSModel.XMSS.WotsAllEndpoints
public import RCSModel.XMSS.LeafBlockVisit
import Mathlib.Data.List.FinRange

/-! A finite description of all 136 rate lanes. Checking the table once with
symbolic endpoint indices covers every choice of parameter, key and payload. -/

@[expose] public section
namespace RCSModel.XMSS.Production

open RCSModel.Extraction.PermCS

inductive LeafWord where
  | parameter (half : Fin 2)
  | address
  | endpoint (chain : LeanXmss.ChainIndex) (half : Fin 2)
  | zero | delimiter | last
  deriving DecidableEq, Repr

def leafWord (block : Fin 8) (lane : Fin 17) : LeafWord :=
  let j := 17*block.val+lane.val
  if p : j < 2 then .parameter ⟨j,p⟩
  else if j=2 then .address else if j=3 then .zero
  else if data : j < 132 then .endpoint ⟨(j-4)/2,by change (j-4)/2<64; omega⟩ ⟨(j-4)%2,by omega⟩
  else if j=132 then .delimiter else if j=135 then .last else .zero

def leafFields : List LeafWord := [.parameter 0,.parameter 1,.address,.zero] ++
  (List.finRange 64).flatMap (fun i => [.endpoint i 0,.endpoint i 1])

def leafWholeBlocks : List (Vector LeafWord 17) :=
  (List.finRange 7).map fun a => Vector.ofFn (leafWord a.castSucc)
def leafLastData : List LeafWord := List.ofFn (fun i : Fin 13 => leafWord 7 ⟨i.val,by omega⟩)

set_option maxRecDepth 4096 in
theorem leafBlocks_fields : leafWholeBlocks.flatMap Vector.toList ++ leafLastData = leafFields := by decide

theorem leafLast_layout : (Vector.ofFn (leafWord 7)).toList =
    leafLastData ++ [.delimiter,.zero,.zero,.last] := by decide

def carryChain (a : Fin 8) : LeanXmss.ChainIndex := (#v[0,6,0,23,0,40,0,57] : Vector (Fin 64) 8)[a.val]

/-- Word descriptors of the formatter, expressed through the signer-wide
endpoint index or the previous block's pending high word. -/
def formatWordSource (a : Fin 8) : LeafWord → PortWord
  | .parameter b => .witness (3+b.val)
  | .address => leafAddressBits
  | .endpoint chain half => if blockFor chain=a then .witness (7+2*(laneFor chain).val+half.val) else .witness 6
  | .zero => .constant 0
  | .delimiter => .constant 1
  | .last => .constant (2^63)

set_option maxRecDepth 4096 in
theorem formatter_rate_layout : ∀ (a : Fin 8) (i : Fin 17),
    (formatter (formatKind a)).sends[formatOut (formatKind a)].getD (5+i.val) (.constant 0) =
      formatWordSource a (leafWord a i) := by decide

def validCarry (a : Fin 8) : LeafWord → Prop
  | .endpoint chain b => blockFor chain=a ∨ (a.val%2=1 ∧ chain=carryChain a ∧ b=1)
  | _ => True

instance (a : Fin 8) : DecidablePred (validCarry a) := fun w => by
  cases w <;> unfold validCarry <;> infer_instance

theorem formatter_carry_layout : ∀ a i, validCarry a (leafWord a i) := by decide

def evalLeafWord (pp : Fin 2 → UInt64) (address : UInt64) (ep : LeanXmss.ChainIndex → Fin 2 → UInt64) :
    LeafWord → UInt64
  | .parameter b => pp b
  | .address => address
  | .endpoint j b => ep j b
  | .zero => 0
  | .delimiter => 1
  | .last => 2^63

end RCSModel.XMSS.Production
end
