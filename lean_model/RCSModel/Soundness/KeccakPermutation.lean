module

public import RCSModel.R1CSKeccakPermCS
public import Statement.Keccak

/-! The permutation used by the exceptional PermCS component and the lane
permutation used by the pinned Keccak protocol agree on every 25-lane state. -/

@[expose] public section
namespace RCSModel.Soundness.KeccakPermutation

open LeanVM.Parameters LeanVM.Semantics

private def tab (n : Nat) (f : Nat → UInt64) : Array UInt64 := (List.range n).toArray.map f

private theorem tab_eq (n : Nat) (f : Nat → UInt64) :
    tab n f = Array.ofFn (fun i : Fin n ↦ f i.val) := by
  ext i h1 h2 <;> simp_all [tab]

private theorem tab_lookup (n : Nat) (f : Nat → UInt64) (i : Nat) (h : i < n) :
    (tab n f)[i]! = f i := by simp [tab_eq,getElem!_pos,h]

private theorem rot_eq (x : UInt64) (n : Nat) :
    VCVio.Algorithms.Keccak.rotl64 x n = Keccak.rot x n := by
  by_cases h : n = 0
  · subst n
    change (x <<< (0:UInt64) ||| x >>> (64:UInt64)) = x
    apply UInt64.toBitVec_inj.mp
    simp
  · simp [VCVio.Algorithms.Keccak.rotl64,Keccak.rot,h]

private def column (a : KeccakState) (x : Nat) : UInt64 :=
  Keccak.lane a x ^^^ Keccak.lane a (x+5) ^^^ Keccak.lane a (x+10) ^^^
    Keccak.lane a (x+15) ^^^ Keccak.lane a (x+20)

private def theta (a : KeccakState) : KeccakState := Vector.ofFn (fun i ↦
  Keccak.lane a i.val ^^^ column a ((i.val%5+4)%5) ^^^ Keccak.rot (column a ((i.val%5+1)%5)) 1)

private def specTheta (a : KeccakState) : Array UInt64 :=
    let c := tab 5 fun x ↦ a.toArray[x]! ^^^ a.toArray[x+5]! ^^^ a.toArray[x+10]! ^^^
      a.toArray[x+15]! ^^^ a.toArray[x+20]!
    let d := tab 5 fun x ↦ c[(x+4)%5]! ^^^ VCVio.Algorithms.Keccak.rotl64 c[(x+1)%5]! 1
    tab 25 (fun i ↦ a.toArray[i]! ^^^ d[i%5]!)

private theorem theta_spec (a : KeccakState) : specTheta a = (theta a).toArray := by
  unfold specTheta
  ext i h1 h2
  · simp [tab_eq]
  · have hi : i < 25 := by simpa [theta] using h2
    rw [← getElem!_pos _ i h1,tab_lookup _ _ _ hi,tab_lookup _ _ _ (Nat.mod_lt _ (by decide))]
    simp only [tab_lookup _ _ _ (Nat.mod_lt _ (by decide : 0 < 5)),rot_eq,theta,
      Vector.getElem_toArray,Vector.getElem_ofFn, column,Keccak.lane, Array.getElem!_eq_getD]
    exact (UInt64.xor_assoc _ _ _).symm

private theorem rho_pi (i : Fin 25) :
    VCVio.Algorithms.Keccak.rhoLUT[i.val]! = keccakRho.getD i.val 0 ∧
    VCVio.Algorithms.Keccak.piLUT[i.val]! = keccakPi i.val := by
  revert i
  decide

private def shuffle (a : KeccakState) : KeccakState :=
  (List.range 25).foldl (fun b i ↦
    b.setIfInBounds (keccakPi i) (Keccak.rot (Keccak.lane a i) (keccakRho.getD i 0)))
    (Vector.replicate 25 0)

private def specStep (a state : Array UInt64) (i : Nat) : Array UInt64 :=
  state.set! VCVio.Algorithms.Keccak.piLUT[i]!
    (VCVio.Algorithms.Keccak.rotl64 a[i]! VCVio.Algorithms.Keccak.rhoLUT[i]!)

private theorem shuffle_spec (a : KeccakState) :
    (List.range 25).foldl (specStep a.toArray) (Array.replicate 25 0) = (shuffle a).toArray := by
  let step := fun (b : Vector UInt64 25) i ↦
    b.setIfInBounds (keccakPi i) (Keccak.rot (Keccak.lane a i) (keccakRho.getD i 0))
  have onestep (i : Nat) (hi : i < 25) (b : KeccakState) :
      specStep a.toArray b.toArray i = (step b i).toArray := by
    obtain ⟨hr,hp⟩ := rho_pi ⟨i,hi⟩
    change VCVio.Algorithms.Keccak.rhoLUT[i]! = _ at hr
    change VCVio.Algorithms.Keccak.piLUT[i]! = _ at hp
    rw [specStep,hr,hp,rot_eq,Array.getElem!_eq_getD,Array.set!_eq_setIfInBounds]
    rfl
  have fold (l : List Nat) (bounds : ∀ i ∈ l, i < 25) (b : KeccakState) :
      l.foldl (specStep a.toArray) b.toArray = (l.foldl step b).toArray := by
    induction l generalizing b with
    | nil => rfl
    | cons i l ih =>
      simp only [List.foldl_cons,onestep i (bounds i (by simp))]
      exact ih (fun k hk ↦ bounds k (List.mem_cons_of_mem _ hk)) (step b i)
  exact fold (List.range 25) (fun _ hi ↦ List.mem_range.mp hi) (Vector.replicate 25 0)

private theorem linear_eq (a : KeccakState) : Keccak.linear a = shuffle (theta a) := by
  unfold Keccak.linear
  apply congrArg shuffle
  ext i hi
  simp [theta,column,Array.getD_eq_getD_getElem?,Vector.toArray_ofFn,Nat.mod_lt _ (by decide : 0 < 5)]

private def chi (b : KeccakState) : KeccakState := Vector.ofFn fun i ↦
  Keccak.lane b i ^^^ (~~~Keccak.lane b (i.val-i.val%5+(i.val+1)%5) &&&
    Keccak.lane b (i.val-i.val%5+(i.val+2)%5))

private def specChi (b : Array UInt64) := tab 25 fun i ↦
  b[i]! ^^^ (~~~b[(i%5+1)%5+5*(i/5)]! &&& b[(i%5+2)%5+5*(i/5)]!)

private theorem chi_eq (b : KeccakState) : specChi b.toArray = (chi b).toArray := by
  ext i hs ht
  · simp [specChi,tab_eq]
  · have hi : i < 25 := by simpa [chi] using ht
    rw [← getElem!_pos _ i hs,specChi,tab_lookup _ _ _ hi]
    have idx (j : Nat) : (i%5+j)%5+5*(i/5) = i-i%5+(i+j)%5 := by omega
    simp only [idx,chi,Keccak.lane,Vector.getElem_toArray,Vector.getElem_ofFn,Array.getElem!_eq_getD,
      show (default : UInt64) = 0 by rfl]

private def finish (a : Array UInt64) (rc : UInt64) := a.set! 0 (a[0]! ^^^ rc)

private theorem finish_eq (a : KeccakState) (rc : UInt64) :
    finish a.toArray rc = (a.setIfInBounds 0 (Keccak.lane a 0 ^^^ rc)).toArray := by
  simp only [finish,Array.set!_eq_setIfInBounds,Array.getElem!_eq_getD,Keccak.lane,
    Vector.toArray_setIfInBounds,show (default : UInt64) = 0 by rfl]

theorem round_eq (a : KeccakState) (rc : UInt64) :
    VCVio.Algorithms.Keccak.round a.toArray rc = (Keccak.round a rc).toArray := by
  change finish (specChi ((List.range 25).foldl (specStep (specTheta a)) (Array.replicate 25 0))) rc =
    ((chi (Keccak.linear a)).setIfInBounds 0 (Keccak.lane (chi (Keccak.linear a)) 0 ^^^ rc)).toArray
  rw [theta_spec,shuffle_spec,← linear_eq,chi_eq,finish_eq]

/-- The exceptional component checks the same permutation as twenty-four
rounds in the standalone protocol. -/
theorem f1600_eq (a : KeccakState) :
    VCVio.Algorithms.Keccak.f1600 a.toArray = (keccakF1600 a).toArray := by
  have constants : (List.range 24).map (fun r ↦ VCVio.Algorithms.Keccak.roundConstants[r]!) =
      keccakRC := by decide
  have fold (rounds : List UInt64) (s : KeccakState) :
      rounds.foldl VCVio.Algorithms.Keccak.round s.toArray =
        (rounds.foldl Keccak.round s).toArray := by
    induction rounds generalizing s with
    | nil => rfl
    | cons r rs ih => simp only [List.foldl_cons,round_eq,ih]
  unfold VCVio.Algorithms.Keccak.f1600 keccakF1600
  rw [← constants,← fold,List.foldl_map]

/-- The PermCS call relation is exactly a receipt for the verifier's
twenty-four-round lane function, including tag, ID and right-zero padding. -/
theorem receipt_iff {w : Nat} (id : UInt64) (fits : 52 ≤ w)
    (p : AbstractPermCS.Ports (R1CSKeccakPermCS.Message w) 0 1) :
    (R1CSKeccakPermCS.keccakComponent id fits).relation p ↔
      ∃ s : KeccakState, p.receive 0 = Fin.rightpad w 0
        (Fin.cons 0 (Fin.cons id (Fin.append (fun i : Fin 25 ↦ s[i.val])
          (fun i : Fin 25 ↦ (keccakF1600 s)[i.val])))) := by
  constructor
  · rintro ⟨input,output,heq,h⟩
    let s : KeccakState := Vector.ofFn input
    have hstate : s.toArray = Array.ofFn input := rfl
    rw [← hstate,f1600_eq] at heq
    have ho (i : Fin 25) : output i = (keccakF1600 s)[i.val] := by
      have read := congrArg (fun a : Array UInt64 ↦ a.getD i.val 0) heq
      simpa [Array.getD_eq_getD_getElem?,i.isLt] using read
    refine ⟨s,?_⟩
    have lanes : (fun i : Fin 25 ↦ s[i.val]) = input := by funext i; simp only [s,Vector.getElem_ofFn]
    rw [lanes, ← funext ho]
    exact h
  · rintro ⟨s,h⟩
    refine ⟨fun i ↦ s[i.val], fun i ↦ (keccakF1600 s)[i.val], ?_, h⟩
    have rep (x : KeccakState) : Array.ofFn (fun i : Fin 25 ↦ x[i.val]) = x.toArray := by
      ext k hk h' <;> simp
    rw [rep,rep,f1600_eq]

end RCSModel.Soundness.KeccakPermutation
