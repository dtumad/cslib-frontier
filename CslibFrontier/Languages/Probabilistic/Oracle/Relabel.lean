/-
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm.Init

/-!
# Relabelling the external queries of a program with private coins

A `ProbOracleComp spec` program draws private coins and queries the external interface `spec`.
A lens `l` between external interfaces extends to the lens `l.withCoins`, which leaves coin draws
alone and acts by `l` on external queries, so `program.mapLens l.withCoins` runs the program
against the other interface with its coins untouched.

## Main definitions

* `PFunctor.Lens.withCoins`: a lens between external interfaces, extended by the identity on
  private coins.

## Main results

* `Cslib.ProbOracleComp.mapLens_withCoins_query`, `Cslib.ProbOracleComp.mapLens_withCoins_sample`:
  an external query is translated and its reply decoded; a sampler is unchanged.
* `Cslib.ProbOracleComp.interpret_mapLens_withCoins`: interpreting a relabelled program answers
  each external query by the handler's answer to the translated query, decoded, and each coin
  draw as before.
* `Cslib.ProbOracleComp.runWith_mapLens_withCoins`, from `Cslib.OracleComp.runWith_mapLens`: the
  same for stateful runs. `Cslib.ProbOracleComp.runWith_mapLens_inlLens_withCoins` is the case of a
  program relabelled into the left of a sum, which only the left oracle runs.

The relabelling equations are in the simp set `interp_norm`, so a concrete relabelled program is
normalized to direct queries of the target interface.
-/

@[expose] public section

universe u u'

namespace PFunctor.Lens

variable {Query : Type u} {Query' : Type u'} {spec : Query → Type} {spec' : Query' → Type}

/-- A lens between external interfaces, extended by the identity on private coins. It is
reducible, so that a relabelled query is seen as a query of the target interface. -/
@[reducible]
def withCoins (l : PFunctor.Lens ⟨Query, spec⟩ ⟨Query', spec'⟩) :
    PFunctor.Lens ⟨ℕ ⊕ Query, Cslib.probOracleSpec spec⟩
      ⟨ℕ ⊕ Query', Cslib.probOracleSpec spec'⟩ where
  toFunA
    | .inl n => .inl n
    | .inr q => .inr (l.toFunA q)
  toFunB
    | .inl _ => id
    | .inr q => l.toFunB q

end PFunctor.Lens

namespace Cslib.OracleComp

universe v w s

/-- Running a relabelled program answers each query of the original by the oracle's answer to the
translated query, decoded; the state is the oracle's. -/
theorem runWith_mapLens {ι : Type u} {κ : Type u'} {spec : OracleSpec.{u, v} ι}
    {target : OracleSpec.{u', v} κ} {σ : Type s} {α : Type w}
    (l : PFunctor.Lens ⟨ι, spec⟩ ⟨κ, target⟩) (oracle : (q : κ) → σ → PMF (target q × σ))
    (program : OracleComp spec α) (state : σ) :
    runWith oracle (program.mapLens l) state =
      runWith (fun q state => (oracle (l.toFunA q) state).map fun r => (l.toFunB q r.1, r.2))
        program state := by
  induction program generalizing state with
  | pure a => rfl
  | liftBind q cont ih =>
    change (oracle (l.toFunA q) state).bind _ =
      ((oracle (l.toFunA q) state).map fun r => (l.toFunB q r.1, r.2)).bind _
    rw [PMF.bind_map]
    exact congrArg _ (funext fun r => ih _ r.2)

end Cslib.OracleComp

namespace Cslib.ProbOracleComp

variable {Query : Type u} {Query' : Type u'} {spec : Query → Type} {spec' : Query' → Type}
  {α : Type}

/-- Relabelling translates an external query and decodes its reply. -/
@[simp] theorem mapLens_withCoins_query (l : PFunctor.Lens ⟨Query, spec⟩ ⟨Query', spec'⟩)
    (q : Query) :
    (query (spec := spec) q).mapLens l.withCoins =
      l.toFunB q <$> query (spec := spec') (l.toFunA q) := rfl

/-- Relabelling the external queries leaves a sampler unchanged. -/
@[simp] theorem mapLens_withCoins_sample (l : PFunctor.Lens ⟨Query, spec⟩ ⟨Query', spec'⟩)
    (program : ProbComp α) :
    (sample (spec := spec) program).mapLens l.withCoins = sample (spec := spec') program := by
  rw [sample_eq_liftLeft, sample_eq_liftLeft, OracleComp.liftLeft, OracleComp.liftLeft,
    PFunctor.FreeM.mapLens_mapLens]
  rfl

/-- Interpreting a relabelled program answers each external query by the handler's answer to the
translated query, decoded, and each coin draw as before. -/
theorem interpret_mapLens_withCoins {m : Type → Type*} [Monad m] [LawfulMonad m]
    (l : PFunctor.Lens ⟨Query, spec⟩ ⟨Query', spec'⟩) (random : (n : ℕ) → m (Fin (n + 1)))
    (oracle : (q : Query') → m (spec' q)) (program : ProbOracleComp spec α) :
    OracleComp.interpret (OracleComp.sumHandler random oracle) (program.mapLens l.withCoins) =
      OracleComp.interpret
        (OracleComp.sumHandler random fun q => l.toFunB q <$> oracle (l.toFunA q)) program := by
  rw [OracleComp.interpret_mapLens]
  congr 1
  funext q
  cases q with
  | inl n => exact id_map _
  | inr q => rfl

/-- Running a relabelled program answers each external query by the oracle's answer to the
translated query, decoded, with private coins fresh as before. -/
theorem runWith_mapLens_withCoins {State : Type*}
    (l : PFunctor.Lens ⟨Query, spec⟩ ⟨Query', spec'⟩)
    (oracle : (q : Query') → State → PMF (spec' q × State)) (program : ProbOracleComp spec α)
    (state : State) :
    runWith oracle (program.mapLens l.withCoins) state =
      runWith (fun q state => (oracle (l.toFunA q) state).map fun r => (l.toFunB q r.1, r.2))
        program state := by
  rw [runWith, OracleComp.runWith_mapLens, runWith]
  congr 1
  funext q st
  cases q with
  | inl n => exact PMF.map_id _
  | inr q => rfl

/-- A program relabelled into the left of a sum of external interfaces is run by the left oracle
alone. -/
theorem runWith_mapLens_inlLens_withCoins {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} {State : Type} (left : (q : ι₁) → StateT State PMF (spec₁ q))
    (right : (q : ι₂) → StateT State PMF (spec₂ q)) (program : ProbOracleComp spec₁ α)
    (state : State) :
    runWith (OracleComp.sumHandler left right) (program.mapLens OracleSpec.inlLens.withCoins)
        state =
      runWith left program state := by
  rw [runWith_mapLens_withCoins]
  exact congrArg (runWith · program state) (funext₂ fun _ _ => PMF.map_id _)

end Cslib.ProbOracleComp

attribute [interp_norm]
  PFunctor.FreeM.mapLens_pure
  PFunctor.FreeM.mapLens_bind'
  PFunctor.FreeM.mapLens_map'
  Cslib.ProbOracleComp.mapLens_withCoins_query
  Cslib.ProbOracleComp.mapLens_withCoins_sample
  Cslib.OracleSpec.inlLens_toFunA
  Cslib.OracleSpec.inlLens_toFunB
  Cslib.OracleSpec.inrLens_toFunA
  Cslib.OracleSpec.inrLens_toFunB
  id_map
