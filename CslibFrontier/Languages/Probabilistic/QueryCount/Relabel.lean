/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Languages.Probabilistic.Relabel

/-!
# Call budgets of relabelled programs

Relabelling a program along a lens replaces each query by one query of the target interface, so
a budget for the program is a budget for the relabelled program under every cost on the target
that charges each translated query at most the original cost.

## Main results

* `Cslib.OracleComp.IsCostBounded.mapLens`: budgets transfer along a lens.
-/

public section

namespace Cslib.OracleComp.IsCostBounded

universe u u' v w

variable {ι : Type u} {κ : Type u'} {spec : OracleSpec.{u, v} ι} {target : OracleSpec.{u', v} κ}
  {α : Type v}

/-- A budget `n` for a program under `cost` is a budget for the program relabelled along `l`
under every cost on the target charging each translated query `l.toFunA q` at most `cost q`. -/
theorem mapLens {cost : ι → ℕ} {cost' : κ → ℕ} (l : PFunctor.Lens ⟨ι, spec⟩ ⟨κ, target⟩)
    (hcost : ∀ q, cost' (l.toFunA q) ≤ cost q) {program : OracleComp spec α} {n : ℕ}
    (h : IsCostBounded cost program n) : IsCostBounded cost' (program.mapLens l) n := by
  induction h with
  | pure a n => exact .pure a n
  | liftBind q cont n _ ih =>
    exact (IsCostBounded.liftBind (l.toFunA q) _ n fun b => ih (l.toFunB q b)).mono
      (Nat.add_le_add_left (hcost q) n)

end Cslib.OracleComp.IsCostBounded
