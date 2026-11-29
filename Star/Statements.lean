-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Star.Extractor

/-!
# 0.5 Statements

The approved statement shapes (annex session, 2026-11-30, changes 1–5), on VCV-io main's names:
- `Pr[p | mx]` is written `Pr{let x ← mx}[p x]`, and `Pr[= a | mx]` is `Pr{let x ← mx}[x = a]`
  (VCV-io removed the discrete notation; `docs/agents/probability-migration.md`);
- `IsUniformSpec.ofFintypeInhabited` is `UniformAnswerMeasure.ofFiniteNonempty`.

Notation:
- `m`: the number of proofs (BBS plus k plugins, so `m = 1 + k`).
- `q`: bounds the prover's random-oracle queries.
- `Pos = q + m`: the positions of fresh random-oracle queries in one complete run (the prover's,
  then the verifier's m).
- `N = |Chal|`.
- `ε`: the acceptance probability of the honest experiment (`starVerifyRun`).
- Probabilities and expectations are in `ℝ≥0∞`, where subtraction truncates at 0.

The optional statement (Q), `starQueryCostStatement`, is deferred (Phase 4, if kept).
-/

open OracleComp OracleSpec ENNReal

namespace Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}

section stmts
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

/-- **(T) The star lemma on a table: the new probability lemma, with no oracles.**

Setting:
- `T`: a deterministic table of run outputs, indexed by challenge vectors `c : Fin P → Chal`
  (the prover's coins fixed);
- `acc`: an acceptance test;
- `idx i` and `ver i`: proof `i`'s position and verification.

Hypothesis: an accepted entry is accepted by every proof at its position.

Then `tableStar`, the algorithm of 0.4 with `rerun` replaced by look-ups in `T`
(`Star/Table.lean`), satisfies:
- success: `Pr_c[acc] − m'·P/N ≤ Pr[success]`;
- cost: the expected number of look-ups is at most `1 + m'·P`;
- shape: on success, `outs i` comes from `T (update c j x)`, with `x ≠ c j`, at the base run's
  position `j` of proof `i`. -/
def starTableStatement : Prop :=
  ∀ (m' P : ℕ) {α : Type} (T : (Fin P → Chal) → α) (acc : (Fin P → Chal) → α → Bool)
    (idx : Fin m' → α → Option (Fin P)) (ver : Fin m' → α → Chal → Bool),
    (∀ c, acc c (T c) = true → ∀ i, ∃ j, idx i (T c) = some j ∧ ver i (T c) (c j) = true) →
    -- success
    (Pr{let c ← $ᵗ (Fin P → Chal)}[acc c (T c) = true] -
        (m' * P : ℝ≥0∞) / Fintype.card Chal ≤
      Pr{let r ← tableStar T acc idx ver}[r.1.isSome]) ∧
    -- cost: look-ups, counting the base look-up even when it is rejected
    expRuns (tableStar T acc idx ver) ≤ 1 + m' * P ∧
    -- shape: `tableStar` returns the base vector `c` and, per proof, the rerun output
    (∀ c outs n, (some (c, outs), n) ∈ support (tableStar T acc idx ver) →
      acc c (T c) = true ∧ ∀ i, ∃ j x, idx i (T c) = some j ∧ x ≠ c j ∧
        outs i = T (Function.update c j x) ∧ idx i (outs i) = some j ∧ ver i (outs i) x = true)

/-- **(F) Faithfulness of the positional run.** For a prover with at most `q` queries, answering
fresh queries by position from a uniform vector is the same as the lazily sampled oracle: a
uniform `c` with `posRun` is accepted with probability `ε`. -/
def posRunFaithfulStatement (S : StarSetting m Stmt Proof Commit H Chal Out) : Prop :=
  ∀ (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ),
    IsQueryBoundP P (· matches .inr _) q →
    letI : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) :=
      UniformAnswerMeasure.ofFiniteNonempty _
    Pr{let cr ← (do let c ← $ᵗ (Fin (q + m) → Chal); let r ← posRun S P q c; pure (c, r))}[
        accRun S cr.1 cr.2 = true] =
      Pr{let b ← starVerifyRun S P}[b = true]

/-- **(X) Star extraction: the main theorem.** For a prover `P` with at most `q` random-oracle
queries:
`ε − m(q+m)/N ≤ Pr[the extractor returns (o, π₂) with ok o and StarPairs S o π₂]`. -/
def starExtractionStatement (S : StarSetting m Stmt Proof Commit H Chal Out) : Prop :=
  ∀ (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ),
    IsQueryBoundP P (· matches .inr _) q →
    letI : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) :=
      UniformAnswerMeasure.ofFiniteNonempty _
    Pr{let b ← starVerifyRun S P}[b = true] - (m * (q + m) : ℝ≥0∞) / Fintype.card Chal ≤
      Pr{let r ← starExtractor S P q}[∃ o π₂, r.1 = some (o, π₂) ∧ S.ok o = true ∧
        StarPairs S o π₂]

/-- **(C) Cost.** The expected number of complete runs is at most `1 + m(q+m)`.
- What counts: complete runs of `posRun` (the prover plus the m verifier queries).
  - The base run always counts, including when it is rejected and the extractor stops.
  - Every rerun counts, successful or not.
- What the expectation ranges over: the centre vector, the prover's frozen coins, and the draws
  without replacement. -/
def starExtractorCostStatement (S : StarSetting m Stmt Proof Commit H Chal Out) : Prop :=
  ∀ (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ),
    IsQueryBoundP P (· matches .inr _) q →
    expRuns (starExtractor S P q) ≤ 1 + (m * (q + m) : ℝ≥0∞)

/-- **(S) Soundness.** For any prover and any `q`, every output `(o, π₂)` has `ok o` and the star
pairs for `o`. -/
def starExtractorSoundStatement (S : StarSetting m Stmt Proof Commit H Chal Out) : Prop :=
  ∀ (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ) o π₂ n,
    (some (o, π₂), n) ∈ support (starExtractor S P q) → S.ok o = true ∧ StarPairs S o π₂

end stmts

end Star
