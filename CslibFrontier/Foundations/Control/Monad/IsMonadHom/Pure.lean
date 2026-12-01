/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Control.Monad.IsMonadHom

/-!
# `pure` as a monad morphism

A computation in `Id` has no effects, so `pure` sends it into any lawful monad while preserving
`pure` and sequencing. Laws stated for an arbitrary monad morphism therefore specialise to
computations whose steps are all `pure`.

## Main results

* `Cslib.IsMonadHom.pure`: `pure` is a monad morphism from `Id` to any lawful monad.
-/

public section

namespace Cslib

universe u v

/-- `pure` is a monad morphism from `Id` to any lawful monad. -/
protected theorem IsMonadHom.pure (m : Type u → Type v) [Monad m] [LawfulMonad m] :
    IsMonadHom Id m (fun x => Pure.pure x) :=
  .mk' (fun _ => rfl) fun x y => (pure_bind x fun a => Pure.pure (y a)).symm

end Cslib
