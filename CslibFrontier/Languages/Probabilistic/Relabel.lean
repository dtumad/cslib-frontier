/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.PFunctor.Free.Lens
public import CslibFrontier.Languages.Probabilistic.Basic

/-!
# Relabelling oracle programs along a lens

A lens from one interface to another sends each query to a query of the other interface and
brings that query's reply back. `PFunctor.FreeM.mapLens` relabels an oracle program along a lens:
the program makes the translated queries and continues with the decoded replies. Embedding a
program into a sum of interfaces, renaming its queries and re-encoding its replies are all
relabellings, so they share the laws of `mapLens`: it is a morphism of monads, it respects
identity and composition of lenses, and interpreting a relabelled program is interpreting the
original against the handler pulled back along the lens (`PFunctor.FreeM.liftM_mapLens`).

## Main results

* `Cslib.OracleComp.mapLens_eq_substitute`: relabelling is substitution by the handler that makes
  the one translated query and decodes its reply.
* `Cslib.OracleComp.interpret_mapLens`: interpreting a relabelled program is interpreting the
  original against the handler pulled back along the lens.
-/

public section

namespace Cslib.OracleComp

universe u u' v v' w x

variable {ι : Type u} {κ : Type u'} {spec : OracleSpec.{u, v} ι} {target : OracleSpec.{u', v'} κ}
  {α : Type w}

/-- Relabelling along a lens replaces each query by one query of the target interface and
decodes its reply. -/
theorem mapLens_eq_substitute (l : PFunctor.Lens ⟨ι, spec⟩ ⟨κ, target⟩)
    (program : OracleComp spec α) :
    program.mapLens l =
      substitute (fun q => PFunctor.FreeM.map (l.toFunB q) (query (spec := target) (l.toFunA q)))
        program := by
  induction program with
  | pure a => rfl
  | liftBind q cont ih =>
    exact congrArg (PFunctor.FreeM.liftBind (P := ⟨κ, target⟩) (l.toFunA q)) (funext fun b => ih _)

/-- Interpreting a relabelled program answers each query of the original by the handler's answer
to the translated query, decoded. -/
theorem interpret_mapLens {κ : Type u'} {target : OracleSpec.{u', v} κ} {m : Type v → Type x}
    [Monad m] [LawfulMonad m] {α : Type v} (l : PFunctor.Lens ⟨ι, spec⟩ ⟨κ, target⟩)
    (oracle : (q : κ) → m (target q)) (program : OracleComp spec α) :
    interpret oracle (program.mapLens l) =
      interpret (fun q => l.toFunB q <$> oracle (l.toFunA q)) program :=
  PFunctor.FreeM.liftM_mapLens l oracle program

end Cslib.OracleComp
