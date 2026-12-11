module

public import RCSModel.Accumulator.HashChain

/-! Injectivity of scalar record encodings and the component-delimited child
record stream. The proof uses the already-checked universal public parser. -/
@[expose] public section
namespace RCSModel.Accumulator.FoldSeed

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.KeccakHash PublicPrefix TensorSemantics

def scalarWords (x : E) : List UInt64 := [(x.limb 0).lane,(x.limb 1).lane]

def decodeScalarWords : List UInt64 → List E
  | a::b::rest => E.ofLimbs (K.ofLane a) (K.ofLane b)::decodeScalarWords rest
  | _ => []

theorem ofLane_lane (a : K) : K.ofLane a.lane = a := by
  simp only [K.ofLane,K.lane,BF64.ofBitVec_toBitVec]

theorem decode_scalarWords (values : List E) : decodeScalarWords (values.flatMap scalarWords) = values := by
  induction values with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,scalarWords,List.cons_append,List.nil_append,
      decodeScalarWords,ofLane_lane,ofLimbs_limb,ih]

theorem recordData_inj {left right : Record} (lbound : left.1 < UInt64.size) (rbound : right.1 < UInt64.size)
    (equal : recordData left = recordData right) : left = right := by
  have raw : foldRecord::left.1.toUInt64::left.2.length.toUInt64::left.2.flatMap scalarWords =
      foldRecord::right.1.toUInt64::right.2.length.toUInt64::right.2.flatMap scalarWords :=
    words_injective equal
  have tags := (List.cons.inj (List.cons.inj raw).2).1
  have payload := (List.cons.inj (List.cons.inj (List.cons.inj raw).2).2).2
  have fields := congrArg decodeScalarWords payload
  rw [decode_scalarWords,decode_scalarWords] at fields
  have numbers := congrArg UInt64.toNat tags
  have kind : left.1 = right.1 := by
    simpa only [Nat.toUInt64,UInt64.toNat_ofNat_of_lt' lbound,UInt64.toNat_ofNat_of_lt' rbound] using numbers
  exact Prod.ext kind fields

theorem _root_.RCSModel.Accumulator.PublicPrefix.ReadTrace.deterministic {α : Type} {p : VerifierProgram α} {left right : List E} {a b : α}
    (first : ReadTrace p left a) (second : ReadTrace p right b) (equal : left = right) : a = b := by
  have one := first.after
  rw [equal,second.after] at one
  exact (VerifierProgram.ret.inj (Option.some.inj one)).symm

theorem child_records_inj (s : Shape) (left right : FoldChild) (lwell : left.WellFormed s)
    (rwell : right.WellFormed s) (equal : left.records = right.records) : left = right := by
  have first := congrArg (fun records : List Record ↦ (records.getD 0 (0,[])).2) equal
  have fresh := congrArg (fun records : List Record ↦ (records.getD 1 (0,[])).2) equal
  have last := congrArg (fun records : List Record ↦ (records.getD 2 (0,[])).2) equal
  have rounds := congrArg (List.drop 3) equal
  simp only [FoldChild.records,List.cons_append,List.nil_append,List.getD_cons_zero] at first
  simp only [FoldChild.records,List.cons_append,List.nil_append,List.getD_cons_succ,List.getD_cons_zero] at fresh last
  simp only [FoldChild.records,List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero] at rounds
  have points := (read_point s s.tensorBits left.inherited.tensor lwell.1 lwell.2.2.1).deterministic
    (read_point s s.tensorBits right.inherited.tensor rwell.1 rwell.2.2.1) first
  have ldim := dimensions_of_wellFormed s left lwell
  have rdim := dimensions_of_wellFormed s right rwell
  have fresh' : encodeFresh left.fresh = encodeFresh right.fresh := by
    simpa only [encodeFresh,encodeOperands,List.append_assoc] using fresh
  have freshClaims := (read_fresh s left.fresh lwell.2.1 ldim lwell.2.2.2.2.2.2.2.2.1).deterministic
    (read_fresh s right.fresh rwell.2.1 rdim rwell.2.2.2.2.2.2.2.2.1) fresh'
  let lk : PointClaim := ⟨s.programId,left.inherited.keccakPoint,left.inherited.keccakValue⟩
  let rk : PointClaim := ⟨s.programId,right.inherited.keccakPoint,right.inherited.keccakValue⟩
  have keccak := (read_point s matrixBits lk rfl lwell.2.2.2.1).deterministic
    (read_point s matrixBits rk rfl rwell.2.2.2.1) last
  have roundData : left.keccak.map encodeRound = right.keccak.map encodeRound := by
    change left.keccak.map (fun q ↦ q.output++[q.beta]++q.input++[q.value]) =
      right.keccak.map (fun q ↦ q.output++[q.beta]++q.input++[q.value])
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map Prod.snd) rounds
  have roundLength : left.keccak.length = right.keccak.length := by
    simpa only [List.length_map] using congrArg List.length roundData
  have roundBytes : left.keccak.flatMap encodeRound = right.keccak.flatMap encodeRound :=
    congrArg List.flatten roundData
  have leftRounds := read_many readRound encodeRound left.keccak (fun q member ↦
    read_round q (lwell.2.2.2.2.2.2.2.2.2.2.2.2.2 q member).1 (lwell.2.2.2.2.2.2.2.2.2.2.2.2.2 q member).2)
  have rightRounds := read_many readRound encodeRound right.keccak (fun q member ↦
    read_round q (rwell.2.2.2.2.2.2.2.2.2.2.2.2.2 q member).1 (rwell.2.2.2.2.2.2.2.2.2.2.2.2.2 q member).2)
  rw [← roundLength] at rightRounds
  have roundClaims := leftRounds.deterministic rightRounds roundBytes
  have kp := congrArg PointClaim.point keccak
  have kv := congrArg PointClaim.value keccak
  cases left with
  | mk lin lf lr =>
    cases right with
    | mk rin rf rr =>
      cases lin
      cases rin
      simp_all only [lk,rk]

def firstChunk : List Record → List Record
  | [] => []
  | record::records => record::records.takeWhile (fun r ↦ r.1 != 0)

theorem firstChunk_children (child : FoldChild) (rest : List FoldChild) :
    firstChunk ((child::rest).flatMap FoldChild.records) = child.records := by
  have tail : ∀ (rounds : List RoundClaim),
      ((rounds.map fun (q : RoundClaim) ↦ ((3:Nat),q.output++[q.beta]++q.input++[q.value])) ++ rest.flatMap FoldChild.records).takeWhile
        (fun r ↦ r.1 != 0) = rounds.map (fun (q : RoundClaim) ↦ ((3:Nat),q.output++[q.beta]++q.input++[q.value])) := by
    intro rounds
    induction rounds with
    | nil => cases rest <;> simp [FoldChild.records]
    | cons q qs ih =>
      rw [List.map_cons,List.cons_append,List.takeWhile_cons]
      simp only [show ((3:Nat) != 0) = true by decide,ite_true]
      rw [ih]
  simpa only [firstChunk,FoldChild.records,List.flatMap_cons,List.cons_append,List.nil_append,
    List.takeWhile_cons,show ((1:Nat) != 0) = true by decide,show ((2:Nat) != 0) = true by decide,ite_true] using
    congrArg (fun records ↦ (0,child.inherited.tensor.point++[child.inherited.tensor.value])::
      (1,child.fresh.operands.native++child.fresh.operands.boolean++child.fresh.operands.slot++
        child.fresh.operands.gamma++child.fresh.operands.scales++child.fresh.source++child.fresh.gateComponents++
        child.fresh.sourceComponents++[child.fresh.value])::
      (2,child.inherited.keccakPoint++[child.inherited.keccakValue])::records) (tail child.keccak)

/-- Kind 0 delimits child records and never appears inside a child. Therefore
the flattened native stream retains every child boundary and every scalar. -/
theorem children_records_inj (s : Shape) (left right : List FoldChild)
    (lwell : ∀ child ∈ left, child.WellFormed s) (rwell : ∀ child ∈ right, child.WellFormed s)
    (equal : left.flatMap FoldChild.records = right.flatMap FoldChild.records) : left = right := by
  induction left generalizing right with
  | nil =>
    cases right with
    | nil => rfl
    | cons child rest => simp [FoldChild.records] at equal
  | cons child rest ih =>
    cases right with
    | nil => simp [FoldChild.records] at equal
    | cons child' rest' =>
      have records := congrArg firstChunk equal
      rw [firstChunk_children,firstChunk_children] at records
      have head := child_records_inj s child child' (lwell child (by simp)) (rwell child' (by simp)) records
      subst child'
      simp only [List.flatMap_cons] at equal
      have tails := List.append_cancel_left equal
      exact congrArg (child::·) (ih rest' (fun q mem ↦ lwell q (by simp [mem]))
        (fun q mem ↦ rwell q (by simp [mem])) tails)

end RCSModel.Accumulator.FoldSeed
end
