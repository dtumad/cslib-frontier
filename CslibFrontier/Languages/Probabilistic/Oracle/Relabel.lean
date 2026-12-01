/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle

/-!
# Relabelling the external queries of a program with private coins

A program with private coins calls `unifSpec ⊕ₒ spec`: uniform sampling on the left, an external
interface on the right. `ProbOracleComp.mapLens l` relabels the external queries along a lens `l`
and leaves the sampling requests alone. It is relabelling along the sum of the identity lens and
`l`, so sequencing, mapping and interpretation follow from the laws of
`PFunctor.FreeM.mapLens`. Embedding a program into one port of a larger interface is the case of
an injection lens.

## Main definitions

* `Cslib.ProbOracleComp.mapLens`: relabel the external queries along a lens, keeping the coins.

## Main results

* `Cslib.ProbOracleComp.mapLens_sample`: private samples are unchanged.
* `Cslib.ProbOracleComp.mapLens_query`: an external query becomes its translated query, with the
  reply decoded.
* `Cslib.ProbOracleComp.mapLens_eq_interpret`: relabelling is interpretation by the handler that
  forwards each sampling request and makes one translated query for each external query.

A call budget transfers along the underlying lens by `OracleComp.IsCostBounded.mapLens`.
-/

public section

namespace Cslib.ProbOracleComp

open OracleComp (sumHandler)

universe u u' w

variable {Query : Type u} {Query' : Type u'} {spec : Query → Type} {spec' : Query' → Type}
  {α β : Type w}

/-- Relabel the external queries of a program along a lens, leaving its private samples alone. -/
@[expose] def mapLens (l : PFunctor.Lens ⟨Query, spec⟩ ⟨Query', spec'⟩)
    (program : ProbOracleComp spec α) : ProbOracleComp spec' α :=
  PFunctor.FreeM.mapLens (PFunctor.Lens.sumMap (PFunctor.Lens.id ⟨ℕ, unifSpec⟩) l) program

/-- Relabelling leaves a returned value unchanged. -/
@[simp] theorem mapLens_pure (l : PFunctor.Lens ⟨Query, spec⟩ ⟨Query', spec'⟩) (a : α) :
    mapLens l (pure a : ProbOracleComp spec α) = pure a := rfl

/-- Relabelling commutes with sequencing. -/
@[simp] theorem mapLens_bind (l : PFunctor.Lens ⟨Query, spec⟩ ⟨Query', spec'⟩)
    (program : ProbOracleComp spec α) (next : α → ProbOracleComp spec β) :
    mapLens l (program >>= next) = mapLens l program >>= fun a => mapLens l (next a) :=
  PFunctor.FreeM.mapLens_bind' _ _ _

/-- Relabelling commutes with mapping the result. -/
@[simp] theorem mapLens_map (l : PFunctor.Lens ⟨Query, spec⟩ ⟨Query', spec'⟩) (f : α → β)
    (program : ProbOracleComp spec α) : mapLens l (f <$> program) = f <$> mapLens l program :=
  PFunctor.FreeM.mapLens_map' _ _ _

/-- An external query becomes its translated query, with the reply decoded. -/
@[simp] theorem mapLens_query (l : PFunctor.Lens ⟨Query, spec⟩ ⟨Query', spec'⟩) (q : Query) :
    mapLens l (query q) = l.toFunB q <$> query (l.toFunA q) := rfl

/-- Private samples are unchanged by relabelling the external queries. -/
@[simp] theorem mapLens_sample (l : PFunctor.Lens ⟨Query, spec⟩ ⟨Query', spec'⟩)
    (program : ProbComp α) : mapLens l (sample program) = sample program := by
  rw [sample_eq_liftLeft, sample_eq_liftLeft]
  exact PFunctor.FreeM.mapLens_mapLens _ _ program

/-- Relabelling is interpretation by the handler that forwards each sampling request and makes
one translated query for each external query. -/
theorem mapLens_eq_interpret {α : Type} (l : PFunctor.Lens ⟨Query, spec⟩ ⟨Query', spec'⟩)
    (program : ProbOracleComp spec α) :
    mapLens l program =
      OracleComp.interpret
        (sumHandler (fun n => OracleComp.query (spec := probOracleSpec spec') (Sum.inl n))
          fun q => l.toFunB q <$> query (l.toFunA q))
        program := by
  rw [mapLens, OracleComp.mapLens_eq_substitute, OracleComp.substitute_eq_interpret]
  exact congrArg (fun handler => OracleComp.interpret handler program)
    (funext fun q => by cases q <;> rfl)

end Cslib.ProbOracleComp
