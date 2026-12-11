module

public import RCSModel.XMSS.Control
public import Statement.LeanXmss

/-!
The signature relation for the deployed single-tree leanXMSS variant. The relation
states the codeword and root equations directly, using the pinned scheme's hash
domains and chain/path functions. It does not use its verification predicate.
-/

@[expose] public section

namespace RCSModel.XMSS

open LeanVM.Semantics

def messageDigest (key : LeanXmss.PublicKeyFields) (message : HashSig.Message)
    (signature : LeanXmss.SignatureFields) : HashSig.Digest :=
  Id.run (LeanXmss.Verification.messageDigest (m := Id) keccakF1600 key.parameter
    signature.leafIndex message signature.randomizer)

def endpoints (key : LeanXmss.PublicKeyFields) (signature : LeanXmss.SignatureFields)
    (digest : HashSig.Digest) : LeanXmss.ChainIndex → HashSig.Digest :=
  fun i => Id.run (LeanXmss.Verification.recoverChain (m := Id) keccakF1600 key.parameter
    signature.leafIndex i (HashSig.digestDigits digest i) (signature.chainValues i))

def recoveredRoot (key : LeanXmss.PublicKeyFields) (signature : LeanXmss.SignatureFields)
    (digest : HashSig.Digest) : HashSig.Digest :=
  let leaf := Id.run (LeanXmss.Verification.leafHash (m := Id) keccakF1600 key.parameter
    signature.leafIndex (endpoints key signature digest))
  Id.run (LeanXmss.Verification.treeFold (m := Id) keccakF1600 key.parameter
    signature.leafIndex signature.authenticationPath 32 leaf)

/-- A signature opens a checksum-133 codeword and authenticates its recovered leaf. -/
def AcceptsFields (key : LeanXmss.PublicKeyFields) (message : HashSig.Message)
    (signature : LeanXmss.SignatureFields) : Prop :=
  let digest := messageDigest key message signature
  LeanXmss.Codeword.Valid digest ∧ recoveredRoot key signature digest = key.root

def Accepts (key : LeanXmss.PublicKey) (message : HashSig.Message)
    (signature : LeanXmss.Signature) : Prop :=
  AcceptsFields key.fields message signature.fields

structure Claim where
  publicKey : LeanXmss.PublicKey
  message : HashSig.Message

/-- Every public statement has a signature satisfying the direct scheme equations. -/
def BatchAccepts (claims : List Claim) : Prop :=
  ∀ claim ∈ claims, ∃ signature, Accepts claim.publicKey claim.message signature

private theorem sequenceFin_id {α : Type} {n : Nat} (f : Fin n → α) :
    HashSig.OverPermutation.sequenceFin (m := Id) f = f := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    rw [HashSig.OverPermutation.sequenceFin]
    rw [ih]
    have bound := i.isLt
    change (if h : i.val = 0 then f 0 else f ⟨i.val - 1 + 1, by omega⟩) = f i
    split
    · next h =>
      apply congrArg f
      apply Fin.ext
      change 0 = i.val
      exact h.symm
    · next h =>
      apply congrArg f
      apply Fin.ext
      change i.val - 1 + 1 = i.val
      omega

/-- The direct signature relation agrees with the pinned scheme's field verifier. -/
theorem verifyFields_iff (key : LeanXmss.PublicKeyFields) (message : HashSig.Message)
    (signature : LeanXmss.SignatureFields) :
    Id.run (LeanXmss.Verification.verifyFields (m := Id) keccakF1600 key message signature)
      = true ↔ AcceptsFields key message signature := by
  unfold AcceptsFields messageDigest recoveredRoot endpoints
  simp only [LeanXmss.Verification.verifyFields, LeanXmss.Verification.otsLeaf,
    LeanXmss.Codeword.decode, Bind.bind, Pure.pure, Id.run]
  split_ifs with h
  · simp [sequenceFin_id, LeanXmss.logLifetime]
    intro _
    exact h
  · simp [h]

/-- Byte encodings are interpreted by the scheme's public parsers on both sides. -/
theorem verifyWithKeccak_iff (key : LeanXmss.PublicKey) (message : HashSig.Message)
    (signature : LeanXmss.Signature) :
    LeanXmss.verifyWithKeccak key message signature = true ↔ Accepts key message signature := by
  exact verifyFields_iff key.fields message signature.fields

end RCSModel.XMSS
