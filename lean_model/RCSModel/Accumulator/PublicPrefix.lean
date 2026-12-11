module

public import RCSModel.Accumulator.RomFixed

/-! A virtual public-reading prefix. These scalar events describe the public
input at which the sponge is seeded; they are not additional runtime proof bytes. -/
@[expose] public section
namespace RCSModel.Accumulator.PublicPrefix

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open TensorSemantics RomSpec

inductive ReadTrace {α : Type} : VerifierProgram α → List E → α → Prop
  | ret (a : α) : ReadTrace (.ret a) [] a
  | read (x : E) (k : E → VerifierProgram α) {values : List E} {result : α}
      (tail : ReadTrace (k x) values result) : ReadTrace (.read k) (x::values) result

theorem ReadTrace.bind {α β : Type} {p : VerifierProgram α} {values tail : List E} {a : α} {b : β}
    (first : ReadTrace p values a) (f : α → VerifierProgram β) (next : ReadTrace (f a) tail b) :
    ReadTrace (p >>= f) (values++tail) b := by
  induction first with
  | ret a => exact next
  | read x k first ih => exact .read x _ (ih next)

theorem ReadTrace.map {α β : Type} {p : VerifierProgram α} {values : List E} {a : α}
    (trace : ReadTrace p values a) (f : α → β) :
    ReadTrace (p >>= fun x ↦ .ret (f x)) values (f a) := by
  simpa only [List.append_nil] using trace.bind (fun x ↦ .ret (f x)) (.ret (f a))

theorem ReadTrace.after_bind {α β : Type} {p : VerifierProgram α} {values : List E} {a : α}
    (trace : ReadTrace p values a) (f : α → VerifierProgram β) (suffix : List Ev) :
    (p >>= f).after (values.map Ev.read++suffix) = (f a).after suffix := by
  induction trace with
  | ret a => rfl
  | read x k trace ih => exact ih

theorem ReadTrace.after {α : Type} {p : VerifierProgram α} {values : List E} {a : α}
    (trace : ReadTrace p values a) : p.after (values.map Ev.read) = some (.ret a) := by
  induction trace with
  | ret a => rfl
  | read x k trace ih => exact ih

theorem read_scalar (x : E) : ReadTrace VerifierProgram.readScalar [x] x := .read x _ (.ret x)

theorem read_scalars (values : List E) (n : Nat) (length : values.length = n) :
    ReadTrace (VerifierProgram.readScalars n) values values := by
  induction values generalizing n with
  | nil => subst n; exact .ret []
  | cons x xs ih =>
    cases n with
    | zero => simp at length
    | succ n =>
      exact (read_scalar x).bind _ ((ih n (by simpa using length)).map (fun xs ↦ x::xs))

def readMany {α : Type} (p : VerifierProgram α) : Nat → VerifierProgram (List α)
  | 0 => .ret []
  | n+1 => do
    let x ← p
    let xs ← readMany p n
    return x::xs

theorem read_many {α : Type} (p : VerifierProgram α) (encode : α → List E) (values : List α)
    (traces : ∀ value ∈ values, ReadTrace p (encode value) value) :
    ReadTrace (readMany p values.length) (values.flatMap encode) values := by
  induction values with
  | nil => exact .ret []
  | cons x xs ih =>
    exact (traces x (by simp)).bind _ ((ih (fun value member ↦ traces value (by simp [member]))).map (fun xs ↦ x::xs))

def encodeCount (count : Nat) : E := E.ofLimbs (K.ofLane count.toUInt64) 0

def decodeCount (value : E) : Nat := (value.limb 0).lane.toNat

theorem decode_encodeCount (count : Nat) (bound : count < UInt64.size) :
    decodeCount (encodeCount count) = count := by
  simp only [decodeCount,encodeCount,limb_ofLimbs,Matrix.cons_val_zero,K.lane,K.ofLane,BF64.toBitVec_ofBitVec]
  exact UInt64.toNat_ofNat_of_lt bound

def readPoint (s : Shape) (bits : Nat) : VerifierProgram PointClaim := do
  let point ← VerifierProgram.readScalars bits
  let value ← VerifierProgram.readScalar
  return ⟨s.programId,point,value⟩

def encodePoint (claim : PointClaim) : List E := claim.point++[claim.value]

theorem read_point (s : Shape) (bits : Nat) (claim : PointClaim)
    (program : claim.programId = s.programId) (length : claim.point.length = bits) :
    ReadTrace (readPoint s bits) (encodePoint claim) claim := by
  cases claim with
  | mk id point value =>
    simp only at program length
    subst id
    exact (read_scalars point bits length).bind _ ((read_scalar value).bind _ (.ret _))

def readRound : VerifierProgram RoundClaim := do
  let output ← VerifierProgram.readScalars wireBits
  let beta ← VerifierProgram.readScalar
  let input ← VerifierProgram.readScalars wireBits
  let value ← VerifierProgram.readScalar
  return ⟨output,beta,input,value⟩

def encodeRound (claim : RoundClaim) : List E := claim.output++[claim.beta]++claim.input++[claim.value]

theorem read_round (claim : RoundClaim) (output : claim.output.length = wireBits) (input : claim.input.length = wireBits) :
    ReadTrace readRound (encodeRound claim) claim := by
  cases claim with
  | mk o b i v =>
    simpa only [readRound,encodeRound,List.append_assoc,List.append_nil] using
      (read_scalars o wireBits output).bind (fun o ↦ do
        let b ← VerifierProgram.readScalar
        let i ← VerifierProgram.readScalars wireBits
        let v ← VerifierProgram.readScalar
        return (⟨o,b,i,v⟩:RoundClaim))
        ((read_scalar b).bind _ ((read_scalars i wireBits input).bind _ ((read_scalar v).bind _ (.ret _))))

end RCSModel.Accumulator.PublicPrefix
end
