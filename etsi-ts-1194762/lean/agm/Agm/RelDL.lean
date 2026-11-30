-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Game
import VCVio.CryptoFoundations.HardnessAssumptions.DiscreteLogRelation

/-!
# B0.6 Lemma L5, first reduction: a relation among the honest elements → DL (affine rel-DL)

The prover's received elements start with the fixed G1 base point `g` (BP1, as in Fuchsbauer,
Kiltz and Loss and in Fuchsbauer, Plouviez and Seurin, where the generator is the first received
element). An **explained environment** `ExplEnv` is an honest environment (an honest issuer, a
hash-to-curve oracle answered from challenge slots) that knows, for every G1 element it sends and
for the honest generators, an explanation `ρ : Option ι → F` over `g` (`ρ none`) and a vector
`t : ι → G` of uniform challenge elements (`ρ (some i)`), its "row". For the honest issuer the
rows use the issuer key (`A_j = (x + e_j)⁻¹·B_j`), so a relation over the received elements
translates (`translate`) into an affine relation `a none • g + Σ_i a (some i) • t i = 0`.

`relFinder` is an affine relation adversary (`AffAdversary`): on `(g, t)` it runs the game once
(`relRun`, with the environment's rows tracked) and returns the translation of the relation the
extractor found (`relOf`). **(R1)** `relDLStatement`: the probability that the run returns a
relation whose translation is nonzero is at most the success of the **named reduction**
`affReduction (relFinder …)` in VCV-io's DL experiment, plus `1/N`. `affReduction` is the
affine form of Jaeger and Tessaro's Lemma 3 (ePrint 2020/1213): VCV-io's
`DiscreteLogRelation.reduction` with the fixed generator added to the basis (coefficients
`x₀ = 1`, `y₀ = 0`); it is written here, not copied. **Annex assumption b)** (discrete
logarithms in G1 are hard, and no relation among the generators can be found) enters here, as
the DL experiment on the right; the relation clause of b) follows from its DL clause for uniform
generators (modelling choice M3). A relation whose translation vanishes is handled by (R2),
issuer-key recovery (`Agm/Bbs/Reductions.lean`).

Definitions only; no proofs.
-/

namespace Agm

open OracleComp OracleSpec ENNReal

/-- An environment with explanations of its G1 elements over the fixed generator `g` and the
challenge elements `t : ι → G` (rows `Option ι → F`, `none` for `g`). -/
structure ExplEnv (F G E ι : Type) (ER : E → Type) where
  σ : Type
  init : ProbComp σ
  /-- Replies, each new G1 element with its row over `(g, t)`. -/
  step : G → (ι → G) → (r : E) → StateT σ ProbComp (ER r × List (G × (Option ι → F)))
  /-- The honest generators, `g` first, with their rows over `(g, t)`. -/
  gens : G → (ι → G) → List (G × (Option ι → F))

variable {F G E ι : Type} {ER : E → Type} [Field F] [AddCommGroup G] [Module F G] [Fintype ι]

/-- The element a row describes: `ρ none • g + Σ_i ρ (some i) • t i`. -/
def rowEval (ρ : Option ι → F) (g : G) (t : ι → G) : G := ρ none • g + ∑ i, ρ (some i) • t i

/-- The rows are right: each evaluates over `(g, t)` to its element. -/
def ExplEnv.Faithful (X : ExplEnv F G E ι ER) : Prop :=
  (∀ g t, ∀ p ∈ X.gens g t, rowEval p.2 g t = p.1) ∧
    ∀ g t r σ z, z ∈ support ((X.step g t r).run σ) → ∀ p ∈ z.1.2, rowEval p.2 g t = p.1

/-- The environment of the game at `(g, t)`, which also records the rows of the received
elements. -/
noncomputable def ExplEnv.track (X : ExplEnv F G E ι ER) (g : G) (t : ι → G) :
    Env unifSpec G E ER where
  σ := X.σ × List (Option ι → F)
  init := do
    let s ← X.init
    pure (s, (X.gens g t).map Prod.snd)
  step r := fun p => do
    let ((rep, gs), s') ← (X.step g t r).run p.1
    pure ((rep, gs.map Prod.fst), (s', p.2 ++ gs.map Prod.snd))

/-- Translate a coefficient list over the received elements into an affine one over `(g, t)`. -/
def translate (v : List F) (rows : List (Option ι → F)) : Option ι → F :=
  fun i => ((v.zip rows).map fun p => p.1 * p.2 i).sum

/-- An affine relation adversary: given `g` and `t`, coefficients over `(g, t)`. -/
abbrev AffAdversary (F G ι : Type) := G → (ι → G) → ProbComp (Option ι → F)

variable [SampleableType F] [Fintype F] [DecidableEq F] [DecidableEq G]

/-- **The affine relation experiment**: rel-DL with the fixed generator in the basis. -/
def affExperiment [FinEnum ι] (g : G) (adv : AffAdversary F G ι) : ProbComp Bool := do
  let x ← $ᵗ (ι → F)
  let a ← adv g (fun i => x i • g)
  return decide (a ≠ 0 ∧ a none • g + ∑ i, a (some i) • (x i • g) = 0)

/-- **The affine reduction to DL**: program `t i = x i • g + y i • Z` and solve for the discrete
logarithm of `Z` (`0` when the denominator vanishes). -/
def affReduction [FinEnum ι] (adv : AffAdversary F G ι) : DiffieHellman.DLogAdversary F G :=
  fun g Z => do
    let x ← $ᵗ (ι → F)
    let y ← $ᵗ (ι → F)
    let a ← adv g (fun i => x i • g + y i • Z)
    return if ∑ i, a (some i) * y i ≠ 0 then
      -(a none + ∑ i, a (some i) * x i) / (∑ i, a (some i) * y i) else 0

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Out : Type} [DecidableEq H]

/-- One run of the game at `(g, t)`, with the rows of the received elements. -/
noncomputable def relRun (A : AlgStarSetting F G m Stmt Proof Commit H Out)
    (X : ExplEnv F G E ι ER) {Inp : Type} (P : AlgProver F G H E ER Inp Out) (inp : Inp)
    (g : G) (t : ι → G) : ProbComp (AlgResult A × List (Option ι → F)) := do
  let z ← algRunSt A (X.track g t) P inp ((X.gens g t).map Prod.fst)
  pure (z.1, z.2.2)

/-- **The relation finder** (an affine relation adversary): run once, translate the relation. -/
noncomputable def relFinder (A : AlgStarSetting F G m Stmt Proof Commit H Out)
    (X : ExplEnv F G E ι ER) {Inp : Type} (P : AlgProver F G H E ER Inp Out) (inp : Inp) :
    AffAdversary F G ι := fun g t => do
  let z ← relRun A X P inp g t
  pure (match relOf A z.1 with
    | some v => translate v z.2
    | none => 0)

/-- **(R1) Relation → DL**, with the reduction named (see the module docstring). `g ≠ 0` is the
fixed G1 base point; the challenge elements are its uniform multiples. -/
def relDLStatement [FinEnum ι] (A : AlgStarSetting F G m Stmt Proof Commit H Out)
    (X : ExplEnv F G E ι ER) {Inp : Type} (P : AlgProver F G H E ER Inp Out) (inp : Inp)
    (g : G) : Prop :=
  X.Faithful → g ≠ 0 →
    Pr{let x ← $ᵗ (ι → F); let z ← relRun A X P inp g (fun i => x i • g)}[
        ∃ v, relOf A z.1 = some v ∧ translate v z.2 ≠ 0] ≤
      Pr{let b ← DiffieHellman.dlogExperiment g (affReduction (relFinder A X P inp))}[b = true] +
        1 / Fintype.card F

end Agm
