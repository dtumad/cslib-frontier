/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- upstream: local-only (test)

import CslibFrontier.Languages.Probabilistic.Oracle.Relabel

/-!
# Relabelling along lenses that decode replies

Every relabelling in the library keeps replies as they are. Here a lens sends two queries to one
and decodes the reply differently for each, a lens has a reply type that depends on the query, and
a program with private coins is relabelled along a lens that decodes replies while its sampling
request goes to the sampler unchanged.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PFunctorLens

open Cslib Cslib.OracleComp

/-- Two Boolean questions merged into one numeric question, each with its own decoder: `true`
asks whether the number is nonzero, and `false` asks whether it is zero. -/
private def merge : PFunctor.Lens ⟨Bool, fun _ => Bool⟩ ⟨Unit, fun _ : Unit => ℕ⟩ :=
  ⟨fun _ => (), fun b n => if b then decide (n ≠ 0) else decide (n = 0)⟩

/-- Ask both questions and return both replies. -/
private def both : OracleComp (fun _ : Bool => Bool) (Bool × Bool) := do
  let a ← query (spec := fun _ : Bool => Bool) true
  let b ← query (spec := fun _ : Bool => Bool) false
  pure (a, b)

/-- Both questions reach the one numeric port, and the same reply `5` is decoded as `true` for
the first and `false` for the second. -/
example : interpret (m := Id) (fun _ => pure 5) (both.mapLens merge) = pure (true, false) := rfl

/-- A question with `n + 1` possible replies, relabelled to a numeric question whose reply is
reduced modulo `n + 1`. The reply type depends on the query. -/
private def reduce : PFunctor.Lens ⟨ℕ, fun n => Fin (n + 1)⟩ ⟨ℕ, fun _ : ℕ => ℕ⟩ :=
  ⟨id, fun n k => Fin.ofNat (n + 1) k⟩

/-- Ask the question with three replies and return the reply as a number. -/
private def third : OracleComp (fun n : ℕ => Fin (n + 1)) ℕ := do
  let r ← query (spec := fun n : ℕ => Fin (n + 1)) 2
  pure r.val

/-- The numeric reply `7` reaches the program as `7 % 3`. -/
example : interpret (m := Id) (fun _ => pure 7) (third.mapLens reduce) = pure 1 := rfl

/-- Draw a private bit, then ask both questions. -/
private def coinThenBoth : ProbOracleComp (fun _ : Bool => Bool) (Fin 2 × Bool × Bool) := do
  let c ← ProbOracleComp.sample (ProbComp.unifFin 1)
  let a ← ProbOracleComp.query true
  let b ← ProbOracleComp.query false
  pure (c, a, b)

/-- Relabelling the external queries along `merge` leaves the sampling request to the sampler,
which answers `1`, and sends both questions to the numeric port, which answers `5`. -/
example :
    interpret (m := Id) (sumHandler (fun n => pure (Fin.last n)) fun _ => pure 5)
      (ProbOracleComp.mapLens merge coinThenBoth) = pure (1, true, false) := rfl

end CslibFrontierTests.PFunctorLens
