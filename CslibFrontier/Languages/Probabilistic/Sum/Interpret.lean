/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Iteration
public import CslibFrontier.Languages.Probabilistic.Sum

/-!
# The right embedding into a sum as an interpretation

`OracleComp.liftRight` embeds a program over `spec₂` into a program over `spec₁ ⊕ₒ spec₂`. It is
the interpretation that answers each call by the same call on the right of the sum
(`liftRight_eq_interpret`). Hence interpreting an embedded program reads only the right side of
the handler, whatever the handler (`interpret_liftRight`), and the embedding commutes with what
interpretation commutes with: replacing every call by a program (`liftRight_interpret`) and
bounded iteration (`liftRight_iterate`).

These are interface lemmas of `liftRight`. They are kept out of `Sum.lean` so that only their
consumers import bounded iteration.
-/

public section

namespace Cslib.OracleComp

universe u₁ u₂ u₃ v w

variable {ι₁ : Type u₁} {ι₂ : Type u₂} {spec₁ : OracleSpec.{u₁, v} ι₁}
  {spec₂ : OracleSpec.{u₂, v} ι₂} {α State : Type v}

/-- The right embedding answers each call by the same call on the right of the sum. -/
theorem liftRight_eq_interpret (program : OracleComp spec₂ α) :
    liftRight (spec₁ := spec₁) program =
      interpret (fun q => query (spec := spec₁ ⊕ₒ spec₂) (.inr q)) program :=
  (liftRight_eq_substitute program).trans (substitute_eq_interpret _ program)

/-- Interpreting an embedded right program reads only the right side of the handler. -/
theorem interpret_liftRight {m : Type v → Type w} [Monad m] [LawfulMonad m]
    (oracle : (q : ι₁ ⊕ ι₂) → m ((spec₁ ⊕ₒ spec₂) q)) (program : OracleComp spec₂ α) :
    interpret oracle (liftRight program) = interpret (fun q => oracle (.inr q)) program := by
  simp only [liftRight_eq_interpret, interpret_interpret, interpret_query]

/-- The right embedding commutes with replacing every call by a program. -/
theorem liftRight_interpret {κ : Type u₃} {target : OracleSpec.{u₃, v} κ}
    (handler : (q : κ) → OracleComp spec₂ (target q)) (program : OracleComp target α) :
    liftRight (spec₁ := spec₁) (interpret handler program) =
      interpret (fun q => liftRight (handler q)) program := by
  simp only [liftRight_eq_interpret, interpret_interpret]

/-- The right embedding commutes with bounded iteration. -/
theorem liftRight_iterate (count : ℕ) (step : State → OracleComp spec₂ State) (initial : State) :
    liftRight (spec₁ := spec₁) (iterate count step initial) =
      iterate count (fun state => liftRight (step state)) initial := by
  simp only [liftRight_eq_interpret, interpret_iterate]

end Cslib.OracleComp
