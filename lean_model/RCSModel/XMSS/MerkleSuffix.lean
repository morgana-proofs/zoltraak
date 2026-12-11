module

public import RCSModel.XMSS.Specification

/-! A Merkle authentication path can be collected a sibling at a time from the
concrete trace. The resulting left-to-right walk agrees with the pinned tree
fold, whose definition recurses from the root towards the leaf. -/

@[expose] public section
namespace RCSModel.XMSS.Production

def parentDigest (parameter : HashSig.PublicParameter) (key : LeanXmss.LeafIndex)
    (level : Nat) (value sibling : HashSig.Digest) : HashSig.Digest :=
  LeanXmss.Verification.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 parameter
    (.node (level+1) (key.val / 2^(level+1)))
    (if key.val.testBit level then HashSig.OverPermutation.nodePayload sibling value
      else HashSig.OverPermutation.nodePayload value sibling)

def pathWalk (parameter : HashSig.PublicParameter) (key : LeanXmss.LeafIndex) :
    Nat → List HashSig.Digest → HashSig.Digest → HashSig.Digest
  | _, [], value => value
  | level, sibling :: rest, value =>
    pathWalk parameter key (level+1) rest (parentDigest parameter key level value sibling)

theorem pathWalk_append (parameter : HashSig.PublicParameter) (key : LeanXmss.LeafIndex)
    (level : Nat) (xs ys : List HashSig.Digest) (value : HashSig.Digest) :
    pathWalk parameter key level (xs++ys) value =
      pathWalk parameter key (level+xs.length) ys (pathWalk parameter key level xs value) := by
  induction xs generalizing level value with
  | nil => simp [pathWalk]
  | cons x xs ih => simp [pathWalk,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private theorem pathWalk_prefix (parameter : HashSig.PublicParameter) (key : LeanXmss.LeafIndex)
    (path : Fin LeanXmss.logLifetime → HashSig.Digest) (n : Nat) (fits : n ≤ LeanXmss.logLifetime)
    (value : HashSig.Digest) :
    pathWalk parameter key 0 (List.ofFn fun i : Fin n ↦ path ⟨i.val,by omega⟩) value =
      LeanXmss.Verification.treeFold (m := Id) LeanVM.Semantics.keccakF1600 parameter key path n value := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ_last,pathWalk_append]
    change pathWalk parameter key (0+(List.ofFn (fun i : Fin n ↦ path ⟨i.val,by omega⟩)).length)
      [path ⟨n,by omega⟩] (pathWalk parameter key 0 (List.ofFn (fun i : Fin n ↦ path ⟨i.val,by omega⟩)) value) = _
    rw [List.length_ofFn,Nat.zero_add,ih (by omega)]
    simp [pathWalk,parentDigest,LeanXmss.Verification.treeFold,HashSig.OverPermutation.foldPath,Bind.bind,
      show n < LeanXmss.logLifetime by omega]

theorem pathWalk_pinned (parameter : HashSig.PublicParameter) (key : LeanXmss.LeafIndex)
    (siblings : List HashSig.Digest) (length : siblings.length=32) (value : HashSig.Digest) :
    ∃ path : Fin LeanXmss.logLifetime → HashSig.Digest,
      pathWalk parameter key 0 siblings value =
        LeanXmss.Verification.treeFold (m := Id) LeanVM.Semantics.keccakF1600 parameter key path 32 value := by
  let path := fun i : Fin LeanXmss.logLifetime ↦ siblings.get ⟨i.val,by have := i.isLt; change i.val < 32 at this; omega⟩
  refine ⟨path,?_⟩
  have entries : (List.ofFn (fun i : Fin 32 ↦ path i)) = siblings := by
    apply List.ext_getElem (by rw [List.length_ofFn,length])
    intro i hi hj
    rw [List.getElem_ofFn]
    rfl
  rw [← pathWalk_prefix parameter key path 32 (by decide) value,entries]

end RCSModel.XMSS.Production
end
