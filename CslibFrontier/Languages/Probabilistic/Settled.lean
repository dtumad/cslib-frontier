/-
Copyright (c) 2026 Alexander Hicks, Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Devon Tuma
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.EvalPure

/-!
# Oracle programs settled by recorded answers

A partial assignment `cache : (q : ι) → Option (spec q)` interprets a program in `Option`,
stopping at the first call it does not answer. The program is *settled* by `cache` at `a` when
this interpretation returns `some a`: every call the program reaches is assigned, and those
answers lead to `a`.

A stateful oracle *records its answers* when each call keeps what its state already records and
adds its own reply. What the final state of a supported run records then settles the program at
the run's result. A total oracle that agrees with an assignment on the assigned calls evaluates
a settled program to its result, and a stateful oracle that answers the assigned calls from one
state without changing it runs the program as `pure` from that state. A caching oracle answers a
recorded call without changing its state, so these replay any of its runs from every state that
retains the answers the run recorded.

For two total answer functions, `OracleComp.interpret_id_congr` states the same locality through
the list of requests `queriesWith`. A partial assignment states it without choosing answers for
the requests that are not reached.

## Main results

* `Cslib.OracleComp.interpret_eq_some_of_mem_support_runWith`: a supported run of an oracle that
  records its answers keeps what the initial state recorded, and what the final state records
  settles the program at the run's result.
* `Cslib.OracleComp.evalPure_eq_of_interpret_eq_some`: a total oracle that agrees with the
  assignment evaluates a settled program to its result.
* `Cslib.OracleComp.run_interpret_eq_pure_of_interpret_eq_some`: a stateful oracle that answers
  the assigned calls without changing its state replays a settled program from that state.

## References

Adapted from `OracleComp.simulateQ_toPartialImpl_of_mem_support_run_simulateQ`,
`OracleSpec.QueryCache.evalWithAnswerFn_eq_of_agreesWithFn` and
`QueryImpl.run_simulateQ_eq_pure_of_toPartialImpl_frame` in Alexander Hicks's
[VCVio module on reading a random-oracle run off its cache](https://github.com/Verified-zkEVM/VCVio/blob/f4ab076cbd01a397882da37b8a7959aea3ad4c63/VCVio/OracleComp/QueryTracking/RandomOracle/CachePartial.lean).
The first law takes one reading of the oracle's state, where the source takes, for each state, a
set of caches closed backwards along calls; the other two are the source's statements.
-/

public section

namespace Cslib.OracleComp

universe u v w s

variable {ι : Type u} {spec : OracleSpec.{u, v} ι} {α : Type v}

/-- A supported run of an oracle that records its answers keeps what the initial state recorded,
and what the final state records settles the program at the run's result.

`read state` is the partial assignment that `state` records: a cache, read as a function. The
hypothesis `step` asks that each supported call keeps the recorded answers and records its own
reply. -/
theorem interpret_eq_some_of_mem_support_runWith {σ : Type s}
    (oracle : (q : ι) → σ → PMF (spec q × σ)) (read : σ → (q : ι) → Option (spec q))
    (step : ∀ q state reply next, (reply, next) ∈ (oracle q state).support →
      (∀ q' v, read state q' = some v → read next q' = some v) ∧ read next q = some reply)
    (program : OracleComp spec α) {state final : σ} {result : α}
    (hrun : (result, final) ∈ (runWith oracle program state).support) :
    (∀ q v, read state q = some v → read final q = some v) ∧
      interpret (read final) program = some result := by
  induction program using OracleComp.induction generalizing state with
  | pure a =>
    rw [runWith_pure, PMF.mem_support_pure_iff] at hrun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrun
    exact ⟨fun _ _ h => h, rfl⟩
  | query_bind q cont ih =>
    rw [runWith_freeMBind, runWith_query, PMF.mem_support_bind_iff] at hrun
    obtain ⟨⟨reply, next⟩, hstep, hrest⟩ := hrun
    obtain ⟨hnext, hsettled⟩ := ih reply hrest
    obtain ⟨hkeep, hreply⟩ := step q state reply next hstep
    refine ⟨fun q' v h => hnext q' v (hkeep q' v h), ?_⟩
    rw [PFunctor.FreeM.bind_eq_bind, interpret_bind, interpret_query, hnext q reply hreply]
    exact hsettled

/-- A total oracle that agrees with the assignment evaluates a settled program to its result.
Only the calls the program reaches need to be assigned. -/
theorem evalPure_eq_of_interpret_eq_some (h : (q : ι) → spec q)
    (cache : (q : ι) → Option (spec q)) (agree : ∀ q reply, cache q = some reply → h q = reply)
    (program : OracleComp spec α) {result : α} (settled : interpret cache program = some result) :
    evalPure h program = result := by
  induction program using OracleComp.induction with
  | pure a => exact Option.some.inj settled
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, interpret_bind, interpret_query] at settled
    obtain ⟨reply, hreply, hrest⟩ := Option.bind_eq_some_iff.mp settled
    rw [PFunctor.FreeM.bind_eq_bind, evalPure_bind, evalPure_query, agree q reply hreply]
    exact ih reply hrest

/-- A stateful oracle that answers each assigned call with its assigned reply, from the state
`state` and without changing it, runs a settled program as `pure` of the settled result at
`state`. Only the calls the program reaches need to be assigned. -/
theorem run_interpret_eq_pure_of_interpret_eq_some {m : Type v → Type w} [Monad m]
    [LawfulMonad m] {σ : Type v} (oracle : (q : ι) → StateT σ m (spec q))
    (cache : (q : ι) → Option (spec q)) (state : σ)
    (hit : ∀ q reply, cache q = some reply → (oracle q).run state = pure (reply, state))
    (program : OracleComp spec α) {result : α} (settled : interpret cache program = some result) :
    (interpret oracle program).run state = pure (result, state) := by
  induction program using OracleComp.induction with
  | pure a =>
    obtain rfl := Option.some.inj settled
    rfl
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, interpret_bind, interpret_query] at settled
    obtain ⟨reply, hreply, hrest⟩ := Option.bind_eq_some_iff.mp settled
    rw [PFunctor.FreeM.bind_eq_bind, interpret_bind, interpret_query, StateT.run_bind,
      hit q reply hreply, pure_bind]
    exact ih reply hrest

end Cslib.OracleComp
