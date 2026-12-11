module

public import RCSModel.Soundness.SharedStep
public import Mathlib.Data.List.Forall2

/-! Actual scalar-parser metadata for a shared round. Each active message has
its derived coefficient checked algebraically; inactive replies are constants. -/
@[expose] public section
namespace RCSModel.Soundness.SharedMessages

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Protocol.EndToEnd.Complete
open RCSModel.Standalone RCSModel.VerifierProgramLogic SharedChallenge SharedStep

abbrev Descriptor := Mode × E

def ordinaryDescriptor (pair : Bool × E) : Descriptor :=
  ⟨if pair.1 then .plain else .inactive,pair.2⟩

def chiDescriptor : Option (E × Option E) → Descriptor
  | none => ⟨.inactive,0⟩
  | some (claim,mode) => ⟨mode.elim Mode.plain Mode.equality,claim⟩

noncomputable def ordinaryReplies (pairs : List (Bool × E)) (messages : List (List E)) : List (Polynomial E) :=
  List.zipWith (fun pair msg => if pair.1 then listPoly msg else Polynomial.C pair.2) pairs messages

noncomputable def chiReply (chi : Option (E × Option E)) (message : List E) : Polynomial E :=
  if chi.isSome then listPoly message else Polynomial.C 0

def ValidReply (descriptor : Descriptor) (reply : Polynomial E) : Prop :=
  Relation descriptor.1 descriptor.2 reply ∧ reply.natDegree ≤ 3

theorem ordinary_metadata (pairs : List (Bool × E)) (msgs : List (List E))
    (actual : PossibleReturn (messages pairs) msgs) :
    List.Forall₂ ValidReply (pairs.map ordinaryDescriptor) (ordinaryReplies pairs msgs) := by
  induction pairs generalizing msgs with
  | nil =>
    have eq := (possible_ret_iff _ _).mp actual
    subst msgs
    exact .nil
  | cons pair rest ih =>
    unfold messages at actual
    rw [List.mapM_cons] at actual
    simp only [possible_bind_iff] at actual
    obtain ⟨msg,head,tail,remaining,last⟩ := actual
    have eq := (possible_ret_iff _ _).mp last
    subst msgs
    change List.Forall₂ ValidReply (ordinaryDescriptor pair::rest.map ordinaryDescriptor)
      ((if pair.1 then listPoly msg else Polynomial.C pair.2)::ordinaryReplies rest tail)
    refine .cons ?_ (ih tail remaining)
    rcases pair with ⟨live,claim⟩
    cases live with
    | false => exact ⟨inactive_decoded claim,by simp⟩
    | true => exact plain_decoded claim msg head

theorem chi_metadata (chi : Option (E × Option E)) (msg : List E)
    (actual : PossibleReturn (chiRead chi) msg) : ValidReply (chiDescriptor chi) (chiReply chi msg) := by
  cases chi with
  | none => exact ⟨inactive_decoded 0,by simp [chiReply]⟩
  | some pair =>
    rcases pair with ⟨claim,mode⟩
    cases mode with
    | none => exact plain_decoded claim msg actual
    | some factor =>
      unfold chiRead at actual
      simp only [possible_bind_iff] at actual
      obtain ⟨tail,read,last⟩ := actual
      have eq := (possible_ret_iff _ _).mp last
      subst msg
      have width := SharedRound.read_length _ _ read
      refine ⟨?_,(natDegree_listPoly _).trans (by simp [width])⟩
      simpa only [Relation,chiDescriptor,chiReply,Option.elim_some,Option.isSome_some,ite_true,eval_listPoly]
        using split_some factor claim tail

def descriptors (state : RoundState) (chi : Option (E × Option E)) : List Descriptor :=
  (((liveFlags state).zip state.target).map ordinaryDescriptor) ++ [chiDescriptor chi]

noncomputable def replies (state : RoundState) (chi : Option (E × Option E)) (data : List (List E) × List E) : List (Polynomial E) :=
  ordinaryReplies ((liveFlags state).zip state.target) data.1 ++ [chiReply chi data.2]

theorem metadata (state : RoundState) (chi : Option (E × Option E)) (data : List (List E) × List E)
    (actual : PossibleReturn (readPhase state chi) data) :
    List.Forall₂ ValidReply (descriptors state chi) (replies state chi data) := by
  unfold readPhase at actual
  simp only [possible_bind_iff] at actual
  obtain ⟨ordinary,ro,chiMsg,rc,last⟩ := actual
  have equal := (possible_ret_iff _ _).mp last
  subst data
  exact List.rel_append (ordinary_metadata _ ordinary ro) (.cons (chi_metadata chi chiMsg rc) .nil)

theorem get_metadata {ds : List Descriptor} {ps : List (Polynomial E)}
    (valid : List.Forall₂ ValidReply ds ps) (index : Nat) (bound : index < ds.length) :
    ValidReply (ds.getD index (.inactive,0)) (ps.getD index 0) := by
  induction valid generalizing index with
  | nil => simp at bound
  | cons head rest ih =>
    cases index with
    | zero => exact head
    | succ index =>
      simp only [List.length_cons,Nat.succ_lt_succ_iff] at bound
      simpa only [List.getD_cons_succ] using ih index bound

end RCSModel.Soundness.SharedMessages
end
