module

public import Mathlib.Tactic.IntervalCases
public import Lean.Elab.Tactic.Omega

/-!
The packed control words in `src/programs/xmss_dsl/circuit.rs`. These lemmas
describe the actual word operations before their lowering into constraint rows.
-/

@[expose] public section

namespace RCSModel.XMSS

def slice (word : BitVec 64) (first width : Nat) : BitVec 64 :=
  (word >>> first) &&& BitVec.ofNat 64 (2 ^ width - 1)

/-- The conditional target operation used by batch and path dispatch. -/
def selectWord (flag : Bool) (yes no : BitVec 64) : BitVec 64 :=
  no ^^^ ((if flag then -1 else 0) &&& (yes ^^^ no))

theorem selectWord_eq (flag : Bool) (yes no : BitVec 64) :
    selectWord flag yes no = if flag then yes else no := by
  have cancel (a b : Bool) : (a ^^ (b ^^ a)) = b := by
    cases a <;> cases b <;> rfl
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  cases flag <;> interval_cases i <;> simp [selectWord, cancel]

/-- The four chain components occupy IDs 4 through 7 in the declared registry. -/
def chainTarget (position : BitVec 2) : BitVec 64 :=
  4 ^^^ position.zeroExtend 64

theorem chainTarget_eq (position : BitVec 2) :
    chainTarget position = 4 + position.zeroExtend 64 := by
  revert position
  decide

/-- Leaf index, chain ordinal, then chain position; bit 32 is the zero layer bit. -/
def chainContext (key : BitVec 32) (ordinal : BitVec 6) (position : BitVec 2) :
    BitVec 64 :=
  key.zeroExtend 64 ^^^ (ordinal.zeroExtend 64 <<< 33) ^^^
    (position.zeroExtend 64 <<< 39)

def chainHeader (context : BitVec 64) : BitVec 64 :=
  slice context 0 32 ^^^ (slice context 32 1 <<< 37) ^^^ (1 <<< 38) ^^^
    (slice context 33 6 <<< 45) ^^^ (slice context 39 2 <<< 43)

/-- `sponge_short` decompresses the seven address type/step bits. -/
def shortAddress (header : BitVec 64) : BitVec 64 :=
  slice header 0 38 ^^^ (slice header 38 7 <<< 56)

theorem chain_address (key : BitVec 32) (ordinal : BitVec 6) (position : BitVec 2) :
    shortAddress (chainHeader (chainContext key ordinal position)) =
      key.zeroExtend 64 ^^^ (1 <<< 56) ^^^ (position.zeroExtend 64 <<< 61) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  interval_cases i <;> simp [shortAddress, chainHeader, chainContext, slice]

/-- The ordinal travels in payload lane six, outside the chain address. -/
theorem chain_payload_ordinal (key : BitVec 32) (ordinal : BitVec 6)
    (position : BitVec 2) :
    slice (chainHeader (chainContext key ordinal position)) 45 6 =
      ordinal.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  interval_cases i <;> simp [chainHeader, chainContext, slice]

theorem chain_context_position (key : BitVec 32) (ordinal : BitVec 6)
    (position : BitVec 2) :
    slice (chainContext key ordinal position) 39 2 = position.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  interval_cases i <;> simp [chainContext, slice]

/-- The six-bit Merkle level reaches its terminal dispatch exactly at level 32. -/
theorem path_terminal_bit (level : BitVec 5) :
    (level.zeroExtend 6 + 1).getLsbD 5 = true ↔ level = 31 := by
  revert level
  decide

theorem batch_count_decreases {remaining count : Nat}
    (h : remaining + 1 = count) : remaining < count := by
  omega

/-- The formatter consumes all 64 endpoints over the eight rate blocks. -/
def blockCounts : List Nat := [7, 8, 9, 8, 9, 8, 9, 6]
def blockStarts : List Nat := [0, 7, 15, 24, 32, 41, 49, 58]

theorem blockCounts_total : blockCounts.sum = 64 := by decide

theorem blockStarts_next (i : Fin 7) :
    blockStarts[i.val + 1]! = blockStarts[i.val]! + blockCounts[i.val]! := by
  revert i
  decide

def digitSum : List (Fin 4) → Nat
  | [] => 0
  | digit :: rest => digit.val + digitSum rest

def chainHashes : List (Fin 4) → Nat
  | [] => 0
  | digit :: rest => 3 - digit.val + chainHashes rest

theorem digitSum_add_chainHashes (digits : List (Fin 4)) :
    digitSum digits + chainHashes digits = 3 * digits.length := by
  induction digits with
  | nil => rfl
  | cons digit rest ih =>
    have bound := digit.isLt
    simp only [digitSum, chainHashes, List.length_cons]
    omega

/-- WOTS+C's checksum fixes the number of actual chain hash calls. -/
theorem valid_codeword_chainHashes (digits : List (Fin 4))
    (length : digits.length = 64) (checksum : digitSum digits = 133) :
    chainHashes digits = 59 := by
  have h := digitSum_add_chainHashes digits
  omega

theorem total_permutations (digits : List (Fin 4))
    (length : digits.length = 64) (checksum : digitSum digits = 133) :
    1 + chainHashes digits + 8 + 32 = 100 := by
  rw [valid_codeword_chainHashes digits length checksum]

end RCSModel.XMSS
