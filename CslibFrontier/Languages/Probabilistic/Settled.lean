/-
Copyright (c) 2026 Alexander Hicks, Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks, Devon Tuma
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Semantics

/-!
# Oracle programs settled by recorded answers

A partial assignment `cache : (q : ι) → Option (spec q)` interprets a program in `Option`,
stopping at the first call it does not answer. The program is *settled* by `cache` at `a` when
this interpretation returns `some a`: every call the program reaches is assigned, and those
answers lead to `a`.

When a stateful oracle records its answers, every supported run is settled by each assignment
that holds what the final state recorded. An oracle that agrees with an assignment on the
assigned calls then returns a settled program's result, and one that also keeps its state on
those calls keeps it through the whole program. Together these replay a run of a caching oracle
from any state that retains the answers the run recorded.

## Main results

* `Cslib.OracleComp.admits_and_interpret_eq_some_of_mem_support_runWith`: a supported run of an
  oracle that records its answers is settled by an assignment admitted at its final state, and
  that assignment is admitted at the initial state.
* `Cslib.OracleComp.interpret_eq_pure_of_interpret_eq_some`: an oracle that agrees with the
  assignment returns the result of a settled program.
* `Cslib.OracleComp.run_interpret_eq_pure_of_interpret_eq_some`: a stateful oracle that answers
  the assigned calls without changing its state replays a settled program from that state.

## References

Adapted from `OracleComp.simulateQ_toPartialImpl_of_mem_support_run_simulateQ`,
`QueryCache.evalWithAnswerFn_eq_of_agreesWithFn` and
`QueryImpl.run_simulateQ_eq_pure_of_toPartialImpl_frame` in Alexander Hicks's
[VCVio module on reading a random-oracle run off its cache](https://github.com/Verified-zkEVM/VCVio/blob/f4ab076cbd01a397882da37b8a7959aea3ad4c63/VCVio/OracleComp/QueryTracking/RandomOracle/CachePartial.lean).
-/

public section

namespace Cslib.OracleComp

universe u v w s

variable {ι : Type u} {spec : OracleSpec.{u, v} ι} {α : Type v}

/-- A supported run is settled by an assignment that is admitted at its final state, and that
assignment is admitted at the initial state.

The predicate `admits state` says that `cache` holds the answers that `state` has recorded. The
hypothesis `step` asks that an assignment admitted after a call was admitted before it and
assigns that call its reply. For a caching oracle, `admits` holds of the caches that `cache`
extends. -/
theorem admits_and_interpret_eq_some_of_mem_support_runWith {σ : Type s}
    (oracle : (q : ι) → σ → PMF (spec q × σ)) (cache : (q : ι) → Option (spec q))
    (admits : σ → Prop)
    (step : ∀ q state reply next, (reply, next) ∈ (oracle q state).support →
      admits next → admits state ∧ cache q = some reply)
    (program : OracleComp spec α) {state final : σ} {result : α}
    (hrun : (result, final) ∈ (runWith oracle program state).support) (hfinal : admits final) :
    admits state ∧ interpret cache program = some result := by
  induction program using OracleComp.induction generalizing state with
  | pure a =>
    rw [runWith_pure, PMF.mem_support_pure_iff] at hrun
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrun
    exact ⟨hfinal, rfl⟩
  | query_bind q cont ih =>
    rw [runWith_freeMBind, runWith_query, PMF.mem_support_bind_iff] at hrun
    obtain ⟨⟨reply, next⟩, hstep, hrest⟩ := hrun
    obtain ⟨hnext, hsettled⟩ := ih reply hrest
    obtain ⟨hstate, hreply⟩ := step q state reply next hstep hnext
    refine ⟨hstate, ?_⟩
    rw [PFunctor.FreeM.bind_eq_bind, interpret_bind, interpret_query, hreply]
    exact hsettled

/-- An oracle that answers each assigned call with its assigned reply returns the result of a
settled program without further effect. Only the calls the program reaches need to be assigned. -/
theorem interpret_eq_pure_of_interpret_eq_some {m : Type v → Type w} [Monad m] [LawfulMonad m]
    (oracle : (q : ι) → m (spec q)) (cache : (q : ι) → Option (spec q))
    (agree : ∀ q reply, cache q = some reply → oracle q = pure reply)
    (program : OracleComp spec α) {result : α} (settled : interpret cache program = some result) :
    interpret oracle program = pure result := by
  induction program using OracleComp.induction with
  | pure a =>
    obtain rfl := Option.some.inj settled
    rfl
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, interpret_bind, interpret_query] at settled
    obtain ⟨reply, hreply, hrest⟩ := Option.bind_eq_some_iff.mp settled
    rw [PFunctor.FreeM.bind_eq_bind, interpret_bind, interpret_query, agree q reply hreply,
      pure_bind]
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
