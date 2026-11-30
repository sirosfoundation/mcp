-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Game
import VCVio.CryptoFoundations.HardnessAssumptions.DiscreteLogRelation

/-!
# B0.6 Lemma L5, first reduction: a relation among the honest elements → DL (through rel-DL)

An **explained environment** `ExplEnv` is an honest environment (an honest issuer, a
hash-to-curve oracle answered from challenge slots) that knows, for every G1 element it sends and
for the honest generators, an explanation over a vector `t : ι → G` of uniform challenge elements
(its "rows"). For the honest issuer the rows use the issuer key (A_j = (x + e_j)⁻¹·B_j), so a
relation over the received elements translates (`translate`) into a coefficient vector over `t`.

`relFinder` is a rel-DL adversary in VCV-io's sense (`DiscreteLogRelation.Adversary`): on `t` it
runs the game once (`relRun`, with the environment's rows tracked) and returns the translation
of the first relation the extractor found. **(R1)** `relDLStatement`: the probability that the
run returns a relation whose translation is nonzero is at most the success of the **named
reduction** `DiscreteLogRelation.plainReduction (relFinder …)` in VCV-io's DL experiment, plus
`1/N` (Jaeger and Tessaro, ePrint 2020/1213, Lemma 3; VCV-io's `DiscreteLogRelation.reduction`
and `experiment_le`). **Annex assumption b)** (discrete logarithms in G1 are hard, and no
relation among the generators can be found) enters here, as the DL experiment on the right; the
relation clause of b) follows from its DL clause for uniform generators (modelling choice M3). A relation whose translation vanishes is handled by (R2), issuer-key
recovery (`Agm/Bbs/KeyRec.lean`, `Agm/Bbs/Reductions.lean`).

Definitions only; no proofs.
-/

namespace Agm

open OracleComp OracleSpec ENNReal

/-- An environment with explanations of its G1 elements over challenge elements `t : ι → G`. -/
structure ExplEnv (F G E ι : Type) (ER : E → Type) where
  σ : Type
  init : ProbComp σ
  /-- Replies, each new G1 element with its explanation over `t`. -/
  step : (ι → G) → (r : E) → StateT σ ProbComp (ER r × List (G × (ι → F)))
  /-- The honest generators with their explanations over `t`. -/
  gens : (ι → G) → List (G × (ι → F))

variable {F G E ι : Type} {ER : E → Type} [Field F] [AddCommGroup G] [Module F G] [Fintype ι]

/-- The explanations are right: each evaluates over `t` to its element. -/
def ExplEnv.Faithful (X : ExplEnv F G E ι ER) : Prop :=
  (∀ t, ∀ p ∈ X.gens t, ∑ i, p.2 i • t i = p.1) ∧
    ∀ t r σ z, z ∈ support ((X.step t r).run σ) → ∀ p ∈ z.1.2, ∑ i, p.2 i • t i = p.1

/-- The environment of the game at `t`, which also records the rows of the received elements. -/
noncomputable def ExplEnv.track (X : ExplEnv F G E ι ER) (t : ι → G) : Env unifSpec G E ER where
  σ := X.σ × List (ι → F)
  init := do
    let s ← X.init
    pure (s, (X.gens t).map Prod.snd)
  step r := fun p => do
    let ((rep, gs), s') ← (X.step t r).run p.1
    pure ((rep, gs.map Prod.fst), (s', p.2 ++ gs.map Prod.snd))

/-- Translate a coefficient list over the received elements into one over `t`. -/
def translate (v : List F) (rows : List (ι → F)) : ι → F :=
  fun i => ((v.zip rows).map fun p => p.1 * p.2 i).sum

variable [SampleableType F] [Fintype F] [DecidableEq F] [DecidableEq G]
variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Out : Type} [DecidableEq H]

/-- One run of the game at `t`, with the rows of the received elements. -/
noncomputable def relRun (A : AlgStarSetting F G m Stmt Proof Commit H Out)
    (X : ExplEnv F G E ι ER) {Inp : Type} (P : AlgProver F G H E ER Inp Out) (inp : Inp)
    (t : ι → G) : ProbComp (AlgResult A × List (ι → F)) := do
  let z ← algRunSt A (X.track t) P inp ((X.gens t).map Prod.fst)
  pure (z.1, z.2.2)

/-- **The relation finder** (a rel-DL adversary): run once at `t`, translate the first relation. -/
noncomputable def relFinder (A : AlgStarSetting F G m Stmt Proof Commit H Out)
    (X : ExplEnv F G E ι ER) {Inp : Type} (P : AlgProver F G H E ER Inp Out) (inp : Inp) :
    DiscreteLogRelation.Adversary F G ι unifSpec := fun t => do
  let z ← relRun A X P inp t
  pure (match relOf A z.1 with
    | some v => translate v z.2
    | none => 0)

/-- **(R1) Relation → DL**, with the reduction named (see the module docstring). The challenge
elements are uniform multiples of a generator `g ≠ 0` of G1. -/
def relDLStatement [FinEnum ι] (A : AlgStarSetting F G m Stmt Proof Commit H Out)
    (X : ExplEnv F G E ι ER) {Inp : Type} (P : AlgProver F G H E ER Inp Out) (inp : Inp)
    (g : G) : Prop :=
  X.Faithful → g ≠ 0 →
    Pr{let x ← $ᵗ (ι → F); let z ← relRun A X P inp (fun i => x i • g)}[
        ∃ v, relOf A z.1 = some v ∧ IsRelation z.1.basis v ∧ translate v z.2 ≠ 0] ≤
      Pr{let b ← DiffieHellman.dlogExperiment g
          (DiscreteLogRelation.plainReduction (relFinder A X P inp))}[b = true] +
        1 / Fintype.card F

end Agm
