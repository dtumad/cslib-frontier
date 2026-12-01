/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Devon Tuma
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Settled

/-!
# Runs of a memoized sampler are settled by the final cache

`memoize distribution` answers a repeated query from its list cache and records every fresh
answer, reading the cache by `List.lookup`. A supported run therefore only adds lookups, and the
lookups of its final cache settle the program at the run's result
(`RandomOracle.interpret_lookup_eq_some_of_mem_support_run_memoize`). No uniqueness of cache keys
is needed, and the cached values need not lie in the sampling support. The statement generalizes
the first half of `ROMSignature.interpret_oracle_mono_and_replay` from the uniform digest sampler
to any sampler.

## Main results

* `Cslib.RandomOracle.lookup_mono_of_mem_support_memoize`: one memoized call keeps every lookup
  and stores its reply at the queried key.
* `Cslib.RandomOracle.interpret_lookup_eq_some_of_mem_support_run_memoize`: a supported run keeps
  every lookup and is settled by the lookups of its final cache.
-/

public section

namespace Cslib.RandomOracle

universe u

variable {Query Value α : Type u} [BEq Query] [LawfulBEq Query]

/-- A supported memoized call keeps every lookup of the cache and stores its reply at the queried
key. -/
theorem lookup_mono_of_mem_support_memoize (distribution : Query → PMF Value) {key : Query}
    {cache next : List (Query × Value)} {value : Value}
    (h : (value, next) ∈ (memoize distribution key cache).support) :
    (∀ q v, cache.lookup q = some v → next.lookup q = some v) ∧ next.lookup key = some value := by
  rcases (mem_support_memoize_iff _ _ _ _).mp h with ⟨hlookup, hnext⟩ | ⟨hnone, -, hnext⟩
  · obtain rfl : next = cache := hnext
    exact ⟨fun _ _ hq => hq, hlookup⟩
  · obtain rfl : next = (key, value) :: cache := hnext
    refine ⟨fun q v hq => ?_, List.lookup_cons_self⟩
    by_cases hqk : q = key
    · subst hqk
      rw [hnone] at hq
      cases hq
    · rwa [List.lookup_cons_of_ne hqk]

/-- A supported run of a memoized sampler keeps every lookup of the initial cache, and the lookups
of the final cache settle the program at the run's result. -/
theorem interpret_lookup_eq_some_of_mem_support_run_memoize (distribution : Query → PMF Value)
    (program : OracleComp (fun _ : Query => Value) α) {cache final : List (Query × Value)}
    {result : α}
    (hrun : (result, final) ∈
      ((OracleComp.interpret (memoize distribution) program).run cache).support) :
    (∀ q v, cache.lookup q = some v → final.lookup q = some v) ∧
      OracleComp.interpret (fun q => final.lookup q) program = some result := by
  rw [← OracleComp.runWith_eq_run_interpret] at hrun
  exact OracleComp.interpret_eq_some_of_mem_support_runWith (memoize distribution)
    (fun c q => c.lookup q) (fun _ _ _ _ => lookup_mono_of_mem_support_memoize distribution)
    program hrun

end Cslib.RandomOracle
