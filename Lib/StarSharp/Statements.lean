-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import StarSharp.Defs
import Star.Statements
import VCVio.CryptoFoundations.Rewinding.Eager

/-!
# S.1 Statements: the sharper analysis

The extractor `starExtractor`, the acceptance probability `ε` (`starVerifyRun`), the table
algorithm `tableStar` and the count `expRuns` are those of `../star`, imported unchanged. Only the
analysis is sharper: the number of proofs `m` (resp. `m'`) in the loss and the cost becomes a
multiplicity `d`.

Notation as in `Star/Statements.lean`: `m` proofs, `q` prover queries, `Pos = q + m` positions,
`N = |Chal|`; probabilities and expectations in `ℝ≥0∞`, where subtraction truncates at 0.

* (T′) `starTableSharpStatement`: (T) under `PosMult T idx d`, with `d` in place of `m'`.
* (P₂) `eagerTablePrefixStatement`: Prefix across proofs. In every table of the eager table, two
  reruns that agree below `j` have the same hash input at position `j`, whichever proofs sit
  there.
* (B) `eagerTablePosMultStatement`: the bridge. `HashMult S d` gives `PosMult F idx d` for every
  table `F` of the eager table.
* (X′) `starExtractionSharpStatement`, (C′) `starExtractorCostSharpStatement`: (X) and (C) under
  `HashMult S d`, with `d` in place of `m`.
* (M) `hashMultCardStatement`: `HashMult S m` always holds, so (X′) and (C′) at `d = m` are (X)
  and (C).
-/

open OracleComp OracleSpec ENNReal

namespace Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}

section table
variable [DecidableEq Chal] [Fintype Chal] [SampleableType Chal]

/-- **(T′) The star lemma on a table, with position multiplicity `d`.** (T), with one more
hypothesis, `PosMult T idx d`: for every position `j` and centre `c`, at most `d` proofs sit at
`j` in an entry `T (update c j x)`. Then:
- success: `Pr_c[acc] − d·P/N ≤ Pr[success]`;
- cost: the expected number of look-ups is at most `1 + d·P`;
- shape: as in (T). -/
def starTableSharpStatement : Prop :=
  ∀ (m' P d : ℕ) {α : Type} (T : (Fin P → Chal) → α) (acc : (Fin P → Chal) → α → Bool)
    (idx : Fin m' → α → Option (Fin P)) (ver : Fin m' → α → Chal → Bool),
    (∀ c, acc c (T c) = true → ∀ i, ∃ j, idx i (T c) = some j ∧ ver i (T c) (c j) = true) →
    PosMult T idx d →
    -- success
    (Pr{let c ← $ᵗ (Fin P → Chal)}[acc c (T c) = true] -
        (d * P : ℝ≥0∞) / Fintype.card Chal ≤
      Pr{let r ← tableStar T acc idx ver}[r.1.isSome]) ∧
    -- cost: look-ups, counting the base look-up even when it is rejected
    expRuns (tableStar T acc idx ver) ≤ 1 + d * P ∧
    -- shape: as in (T)
    (∀ c outs n, (some (c, outs), n) ∈ support (tableStar T acc idx ver) →
      acc c (T c) = true ∧ ∀ i, ∃ j x, idx i (T c) = some j ∧ x ≠ c j ∧
        outs i = T (Function.update c j x) ∧ idx i (outs i) = some j ∧ ver i (outs i) x = true)

end table

section eager
variable [DecidableEq H] [Fintype Chal] [Inhabited Chal]

/-- **(P₂) Prefix across proofs.** In every table `F` of the eager table of `posRun` under the
fixed-tape policy: if `c` and `c'` agree below `j`, proof `i` sits at `j` in `F c` and proof `i'`
sits at `j` in `F c'`, then the two hash inputs are equal (both are the `j`-th fresh input).
`eagerTable_hashOf_eq` is the case `i' = i`. -/
def eagerTablePrefixStatement (S : StarSetting m Stmt Proof Commit H Chal Out) : Prop :=
  ∀ (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ)
    (F : (Fin (q + m) → Chal) → RunOut m q Out),
    F ∈ support (Rewinding.fixedTape.eagerTable (posRun S P q)) →
    ∀ (c c' : Fin (q + m) → Chal) (j : Fin (q + m)), (∀ k, k < j → c k = c' k) →
    ∀ i i' : Fin m, (F c).idx i = some j → (F c').idx i' = some j →
      S.hashOf i (F c).out = S.hashOf i' (F c').out

/-- **(B) The bridge.** Hash multiplicity `d` gives position multiplicity `d` for every table `F`
of the eager table, with positions `idx i r = r.idx i`. -/
def eagerTablePosMultStatement (S : StarSetting m Stmt Proof Commit H Chal Out) : Prop :=
  ∀ d : ℕ, HashMult S d →
  ∀ (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ)
    (F : (Fin (q + m) → Chal) → RunOut m q Out),
    F ∈ support (Rewinding.fixedTape.eagerTable (posRun S P q)) →
    PosMult F (fun i r => r.idx i) d

end eager

/-- **(M)** The multiplicity is at most the number of proofs: `HashMult S m` always holds. -/
def hashMultCardStatement (S : StarSetting m Stmt Proof Commit H Chal Out) : Prop :=
  HashMult S m

section stmts
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

/-- **(X′) Star extraction with multiplicity `d`.** For a setting with hash-input multiplicity
`d` and a prover `P` with at most `q` random-oracle queries:
`ε − d(q+m)/N ≤ Pr[the extractor returns (o, π₂) with ok o and StarPairs S o π₂]`.
Same extractor and same `ε` as (X). -/
def starExtractionSharpStatement (S : StarSetting m Stmt Proof Commit H Chal Out) (d : ℕ) :
    Prop :=
  HashMult S d →
  ∀ (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ),
    IsQueryBoundP P (· matches .inr _) q →
    letI : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) :=
      UniformAnswerMeasure.ofFiniteNonempty _
    Pr{let b ← starVerifyRun S P}[b = true] - (d * (q + m) : ℝ≥0∞) / Fintype.card Chal ≤
      Pr{let r ← starExtractor S P q}[∃ o π₂, r.1 = some (o, π₂) ∧ S.ok o = true ∧
        StarPairs S o π₂]

/-- **(C′) Cost with multiplicity `d`.** The expected number of complete runs is at most
`1 + d(q+m)`, counted as in (C). -/
def starExtractorCostSharpStatement (S : StarSetting m Stmt Proof Commit H Chal Out) (d : ℕ) :
    Prop :=
  HashMult S d →
  ∀ (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ),
    IsQueryBoundP P (· matches .inr _) q →
    expRuns (starExtractor S P q) ≤ 1 + (d * (q + m) : ℝ≥0∞)

end stmts

end Star
