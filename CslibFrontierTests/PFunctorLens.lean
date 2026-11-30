/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- upstream: local-only (test)

import CslibFrontier.Languages.Probabilistic.Sum

/-!
# Relabelling along lenses: ports, merged queries and dependent replies

A handler that fails on one port shows which port an embedded program calls, and a handler of
three ports shows where a twice-embedded call lands. A lens may send two queries to one and decode
the reply differently for each, and the reply type may depend on the query.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PFunctorLens

open Cslib Cslib.OracleComp

private abbrev Ask := fun _ : Unit => Bool

/-- Ask one question and return the reply. -/
private def ask : OracleComp Ask Bool := query (spec := Ask) ()

/-- A handler of two ports that answers `true` on the left and fails on the right. -/
private def leftOnly : (q : Unit ⊕ Unit) → Option ((Ask ⊕ₒ Ask) q) :=
  sumHandler (fun _ => some true) (fun _ => none)

/-- A program embedded on the left never reaches the failing right port. -/
example : interpret leftOnly (liftLeft (spec₂ := Ask) ask) = some true := rfl

/-- The same program embedded on the right does reach it. -/
example : interpret leftOnly (liftRight (spec₁ := Ask) ask) = none := rfl

/-- A handler of the three ports `Ask ⊕ₒ (Ask ⊕ₒ Ask)` that answers `true` on the middle port
alone. -/
private def middleOnly : (q : Unit ⊕ (Unit ⊕ Unit)) → Id ((Ask ⊕ₒ (Ask ⊕ₒ Ask)) q)
  | .inl _ => pure false
  | .inr (.inl _) => pure true
  | .inr (.inr _) => pure false

/-- The twice-embedded call lands on the middle port, not on either outer one. -/
example : interpret middleOnly (liftRight (spec₁ := Ask) (liftLeft (spec₂ := Ask) ask)) =
    pure true := rfl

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

end CslibFrontierTests.PFunctorLens
