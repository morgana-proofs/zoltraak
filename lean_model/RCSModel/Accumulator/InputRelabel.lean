module

public import RCSModel.Accumulator.ActualSeeds
public import VCVio.OracleComp.QueryTracking.RandomOracle.AnswerRelabel

/-! Exact invariance of the independent hash/function oracle under the proved
input involution. This theorem retains the complete warm cache and therefore
applies jointly to an adaptive adversary and its subsequent verifier. -/
@[expose] public section
namespace RCSModel.Accumulator.SeedPermutation

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open OracleComp OracleSpec

noncomputable def queries : QueryImpl KeccakCalls (OracleComp KeccakCalls)
  | .inl bytes => callKeccak256 bytes
  | .inr state => callKeccakF1600 (input state)

noncomputable def cache (current : KeccakCalls.QueryCache) : KeccakCalls.QueryCache :=
  QueryCache.ofFn fun
    | .inl bytes => current (.inl bytes)
    | .inr state => current (.inr (input state))

@[simp] theorem cache_hash (current : KeccakCalls.QueryCache) (bytes : Bytes) :
    cache current (.inl bytes) = current (.inl bytes) := rfl

@[simp] theorem cache_function (current : KeccakCalls.QueryCache) (state : KeccakState) :
    cache current (.inr state) = current (.inr (input state)) := rfl

@[simp] theorem cache_empty : cache (∅ : KeccakCalls.QueryCache) = ∅ := by
  apply QueryCache.ext
  intro query
  cases query <;> rfl

@[simp] theorem cache_involutive (current : KeccakCalls.QueryCache) : cache (cache current) = current := by
  apply QueryCache.ext
  intro query
  cases query with
  | inl bytes => rfl
  | inr state =>
    change current (.inr (input (input state))) = current (.inr state)
    rw [input_involutive]

@[simp] theorem cache_hash_update (current : KeccakCalls.QueryCache) (bytes : Bytes) (answer : Digest256) :
    cache (current.cacheQuery (.inl bytes) answer) = (cache current).cacheQuery (.inl bytes) answer := by
  apply QueryCache.ext
  intro query
  cases query with
  | inl other =>
    by_cases h : other = bytes
    · subst other; simp
    · simp [h]
  | inr state => simp

@[simp] theorem cache_function_update (current : KeccakCalls.QueryCache) (state answer : KeccakState) :
    cache (current.cacheQuery (.inr state) answer) =
      (cache current).cacheQuery (.inr (input state)) answer := by
  apply QueryCache.ext
  intro query
  cases query with
  | inl bytes => simp
  | inr other =>
    by_cases h : other = input state
    · subst other
      rw [QueryCache.cacheQuery_self]
      change (current.cacheQuery (.inr state) answer) (.inr (input (input state))) = some answer
      rw [input_involutive,QueryCache.cacheQuery_self]
    · have h' : input other ≠ state := by
        intro equal
        have := congrArg input equal
        rw [input_involutive] at this
        exact h this
      simp [h,h']

/-- The relabeled query and mapped cache return exactly the same answer and
mapped post-cache, not merely the same marginal response distribution. -/
theorem cache_step (query : KeccakCalls.Domain) (current : KeccakCalls.QueryCache) :
    (simulateQ KeccakCalls.randomOracle (queries query)).run (cache current) =ᵈ
      Prod.map id cache <$> (KeccakCalls.randomOracle query).run current := by
  cases query with
  | inl bytes =>
    simp only [queries,callKeccak256,simulateQ_spec_query,randomOracle.run_eq,cache_hash]
    cases current (.inl bytes) <;> simp [map_pure,Prod.map]
  | inr state =>
    simp only [queries,callKeccakF1600,simulateQ_spec_query,randomOracle.run_eq,
      cache_function]
    rw [input_involutive]
    cases h : current (.inr state) with
    | some answer => simp [map_pure,Prod.map]
    | none =>
      simp only [map_bind,map_pure,Prod.map,id_eq,cache_function_update]
      let : MeasurableSpace (KeccakCalls.Range (.inr (input state))) := ⊤
      let : MeasurableSpace (KeccakCalls.Range (.inr state)) := ⊤
      have uniform : ($ᵗ KeccakCalls.Range (.inr (input state)) : ProbComp _) =ᵈ
          ($ᵗ KeccakCalls.Range (.inr state) : ProbComp _) := by
        apply evalDistEq_iff_evalDist_eq.mpr
        exact (SampleableType.evalDist_uniformSample (β := KeccakCalls.Range (.inr (input state)))).trans
          (SampleableType.evalDist_uniformSample (β := KeccakCalls.Range (.inr state))).symm
      exact uniform.bind fun answer => EvalDistEq.refl _

/-- Full adaptive independent-oracle execution is invariant under input
relabeling, jointly with its retained cache. -/
theorem evalDist_run {α : Type} (program : OracleComp KeccakCalls α) (current : KeccakCalls.QueryCache) :
    (simulateQ KeccakCalls.randomOracle (simulateQ queries program)).run (cache current) =ᵈ
      Prod.map id cache <$> (simulateQ KeccakCalls.randomOracle program).run current := by
  have h := OracleComp.evalDistEq_simulateQ_run_map
    (QueryImpl.compose KeccakCalls.randomOracle queries) KeccakCalls.randomOracle cache
    (fun query state => by
      change (simulateQ KeccakCalls.randomOracle (queries query)).run (cache state) =ᵈ _
      exact cache_step query state) program current
  simpa only [QueryImpl.simulateQ_compose] using h

/-- Relabel both stages without resetting the oracle cache. The event may
refer to any adaptive public output and verdict. -/
theorem experiment_relabel {α : Type} (adversary : OracleComp KeccakCalls α)
    (verifier : α → OracleComp KeccakCalls Bool) (event : α × Bool → Prop) :
    Pr{let result ← (LeanVM.Protocol.Rom.romExperiment (simulateQ queries adversary)
      (fun a => simulateQ queries (verifier a)))}[event result.1] =
    Pr{let result ← LeanVM.Protocol.Rom.romExperiment adversary verifier}[event result.1] := by
  let program := adversary >>= fun a => (a,·) <$> verifier a
  have transport := evalDist_run program ∅
  have selected := transport.prEvent_eq (fun result => event result.1)
  simpa only [program,LeanVM.Protocol.Rom.romExperiment,simulateQ_bind,simulateQ_map,cache_empty,
    prEvent_map,Prod.map,id_eq] using selected

end RCSModel.Accumulator.SeedPermutation
end
