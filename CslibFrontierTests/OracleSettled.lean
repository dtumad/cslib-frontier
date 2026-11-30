/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- upstream: local-only (test)

import CslibFrontier.Languages.Probabilistic.Settled
import CslibFrontier.Probability.PMF.Uniform

/-!
# Programs settled by recorded answers: boundary cases

Asking one Boolean question twice separates an oracle that records its answer from one that
draws afresh. A branching program separates the calls a run reaches from the calls it could
make, and an oracle that counts some of its calls shows where a replaying oracle must keep its
state.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.OracleSettled

open Cslib Cslib.OracleComp

private abbrev Ask := fun _ : Unit => Bool

/-- Ask the same question twice. -/
private def twice : OracleComp Ask (Bool × Bool) := do
  let a ← query (spec := Ask) ()
  let b ← query (spec := Ask) ()
  pure (a, b)

/-- No assignment settles `twice` at two different replies. -/
private theorem interpret_twice_ne (cache : (q : Unit) → Option (Ask q)) :
    interpret cache twice ≠ some (true, false) := by
  cases h : cache () <;> simp [twice, h]

/-- An oracle that draws a fresh bit at every call, keeping nothing. -/
private noncomputable def fresh (_ : Unit) (s : Unit) : PMF (Bool × Unit) :=
  (Probability.PMF.uniformOfFintype Bool).map fun b => (b, s)

/-- The fresh oracle answers the two calls differently on some run. -/
private theorem mem_support_runWith_fresh_twice :
    ((true, false), ()) ∈ (runWith fresh twice ()).support := by
  simp [twice, fresh]

/-- The fresh oracle records nothing: no assignment and no predicate on its state meet the
hypothesis of the settlement law, since the law would then settle a run with two different
replies. -/
example (cache : (q : Unit) → Option (Ask q)) (admits : Unit → Prop) (hfinal : admits ()) :
    ¬ ∀ q state reply next, (reply, next) ∈ (fresh q state).support →
      admits next → admits state ∧ cache q = some reply := fun step =>
  interpret_twice_ne cache
    (admits_and_interpret_eq_some_of_mem_support_runWith fresh cache admits step twice
      mem_support_runWith_fresh_twice hfinal).2

/-- An oracle that draws one bit at the first call and remembers it. -/
private noncomputable def remember (_ : Unit) : Option Bool → PMF (Bool × Option Bool)
  | some b => PMF.pure (b, some b)
  | none => (Probability.PMF.uniformOfFintype Bool).map fun b => (b, some b)

/-- Every run of the remembering oracle answers the two calls alike: its final state settles
the program, and no assignment settles it at different replies. -/
example {result : Bool × Bool} {final : Option Bool}
    (hrun : (result, final) ∈ (runWith remember twice none).support) : result.1 = result.2 := by
  obtain ⟨-, hsettled⟩ := admits_and_interpret_eq_some_of_mem_support_runWith remember
    (fun _ => final) (fun state => ∀ b, state = some b → final = some b)
    (fun q state reply next hstep hnext => by
      cases state with
      | some b =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hstep)
        exact ⟨hnext, hnext _ rfl⟩
      | none =>
        have hstep : (reply, next) ∈
            ((Probability.PMF.uniformOfFintype Bool).map fun b => (b, some b)).support := hstep
        obtain ⟨b, -, hb⟩ := (PMF.mem_support_map_iff _ _ _).mp hstep
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
        exact ⟨fun _ h => (nomatch h), hnext _ rfl⟩)
    twice hrun fun _ h => h
  cases final with
  | none => simp [twice] at hsettled
  | some b =>
    obtain rfl : (b, b) = result := by simpa [twice] using hsettled
    rfl

/-- Ask `false`, and ask `true` only when the first reply is `true`. -/
private def branch : OracleComp (fun _ : Bool => Bool) Bool := do
  let b ← query (spec := fun _ : Bool => Bool) false
  if b then query (spec := fun _ : Bool => Bool) true else pure false

/-- An assignment of the first call alone. -/
private def firstOnly : (q : Bool) → Option Bool
  | false => some false
  | true => none

/-- An oracle that keeps its state on the call `false` and counts the call `true`. -/
private def countsTrue : (q : Bool) → StateT ℕ Id Bool
  | false => fun n => pure (false, n)
  | true => fun n => pure (true, n + 1)

/-- The unassigned call is never reached, so the oracle may change its state there: the program
is replayed with the state kept. -/
example (n : ℕ) : (interpret countsTrue branch).run n = pure (false, n) :=
  run_interpret_eq_pure_of_interpret_eq_some countsTrue firstOnly n
    (fun q reply h => by
      cases q with
      | false =>
        obtain rfl : false = reply := by simpa [firstOnly] using h
        rfl
      | true => simp [firstOnly] at h)
    branch (result := false) (by simp [branch, firstOnly])

/-- An oracle that counts every call and answers `false`. -/
private def counting (_ : Bool) : StateT ℕ Id Bool := fun n => pure (false, n + 1)

/-- The counting oracle answers the assigned call as assigned and still ends in another state:
replay with the state kept needs the oracle to keep its state on the assigned calls. -/
example : (interpret counting branch).run 0 ≠ pure (false, 0) := fun h =>
  Nat.succ_ne_zero 0 (congrArg Prod.snd h)

end CslibFrontierTests.OracleSettled
