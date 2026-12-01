-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Extractor
import Socket.Setting
import StarSharp.Statements

/-!
# S0.10 S2 for the pair slots (slots 1 and 2): statements

Notation (as `lean/star`):
- `m` proofs (the core and `P` plugins: `m = P + 1`), a prover `P` with at most `q` hash queries;
- `N = |Chal|`, `ε` the acceptance probability of the honest experiment (`Star.starVerifyRun`);
- `ℓ` bounds every slot's incompatible answers per centre (`PairSlot.Bound`); `ℓ = 1` for slot 1
  with the identity view, the case of Theorem A;
- `d` the hash-input multiplicity (`Star.HashMult S d`, `lean/star-sharp`): at most `d` proofs
  share a hash input; `d ≤ m` always (`Star.hashMultCard`), `d = 1` for the annex instance under
  `RangeStmtEntryInj`;
- probabilities in `ℝ≥0∞`, with truncated subtraction.

Statements:
- (T′) `compatTableStatement`: the table lemma with compatibility and position multiplicity `d`
  (`Star.PosMult`), the new probability lemma (it generalizes star-sharp's (T′): loss `d·P·ℓ/N`,
  cost `1 + d·P·ℓ`);
- (X′) `socketExtractionStatement`: `ε − d(q+m)·ℓ/N ≤ Pr[the extractor returns (o, π₂) with ok o
  and a compatible transcript pair for every proof]`;
- (C′) `socketExtractorCostStatement`: at most `1 + d(q+m)·ℓ` complete runs in expectation;
- the corollaries at `d = m` (`socketExtractionCardStatement`, `socketExtractorCostCardStatement`),
  through `Star.hashMultCard`;
- (S′) `socketExtractorSoundStatement`: every output has `ok` and the compatible pairs;
- (J) `jointMeaningStatement`: compatible pairs, with the core's and the plugins' soundness and
  the wiring, give `JointConclusion` (deterministic);
- **(S2) `s2PairStatement`** (top): `ε − d(q+m)·ℓ/N ≤ Pr[the extractor returns (o, π₂) with ok o
  and, if the core's key is `pk k`, the joint conclusion for `k`]`.

S2 needs no cryptographic assumption: its conclusion is a witness or an explicit failure event
(the key, `B(m) = 0`, a Pedersen relation, a plugin's stated event). The assumptions enter in the
unforgeability statement (`Socket/Statements/Unforge.lean`).
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

section table
variable {Chal : Type} [DecidableEq Chal] [Fintype Chal] [SampleableType Chal]

/-- **(T′) The table lemma with compatibility and position multiplicity.** For a table `T` of run
outputs, an acceptance test `acc`, positions `idx` with position multiplicity `d`
(`Star.PosMult`) and verifiers `ver`, and compatibilities with at most `ℓ` incompatible answers
per centre (each answer incompatible with itself): if an accepted entry is accepted by every proof
at its position, then
- success: `Pr_c[acc] − d·P·ℓ/N ≤ Pr[success]`;
- cost: at most `1 + d·P·ℓ` look-ups in expectation;
- shape: on success, proof `i`'s output comes from `T (update c j x)` with `x` compatible with
  `c j`, at the base's position `j`, accepted with `x`. -/
def compatTableStatement : Prop :=
  ∀ (m' P d ℓ : ℕ) {α : Type} (T : (Fin P → Chal) → α) (acc : (Fin P → Chal) → α → Bool)
    (idx : Fin m' → α → Option (Fin P)) (ver : Fin m' → α → Chal → Bool)
    (compat : Fin m' → Chal → Chal → Bool),
    (∀ i c, compat i c c = false ∧
      (Finset.univ.filter fun x => compat i c x = false).card ≤ ℓ) →
    (∀ c, acc c (T c) = true → ∀ i, ∃ j, idx i (T c) = some j ∧ ver i (T c) (c j) = true) →
    PosMult T idx d →
    (Pr{let c ← $ᵗ (Fin P → Chal)}[acc c (T c) = true] -
        (d * P * ℓ : ℝ≥0∞) / Fintype.card Chal ≤
      Pr{let r ← compatTable T acc idx ver compat}[r.1.isSome]) ∧
    expRuns (compatTable T acc idx ver compat) ≤ 1 + d * P * ℓ ∧
    (∀ c outs n, (some (c, outs), n) ∈ support (compatTable T acc idx ver compat) →
      acc c (T c) = true ∧ ∀ i, ∃ j x, idx i (T c) = some j ∧ compat i (c j) x = true ∧
        outs i = T (Function.update c j x) ∧ idx i (outs i) = some j ∧ ver i (outs i) x = true)

end table

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

/-- Compatible transcript pairs for every proof of `o`. -/
def CompatPairs (S : StarSetting m Stmt Proof Commit H Chal Out) (κ : (i : Fin m) → PairSlot Chal)
    (o : Out) (π₂ : (i : Fin m) → Proof i) : Prop :=
  ∀ i, CompatPair (S.fs i) (κ i) (S.stmt i o) (S.proof i o) (π₂ i)

/-- **(X′) Extraction with compatibility**, hash-input multiplicity `d`. -/
def socketExtractionStatement (S : StarSetting m Stmt Proof Commit H Chal Out)
    (κ : (i : Fin m) → PairSlot Chal) (d ℓ : ℕ) : Prop :=
  HashMult S d → (∀ i, (κ i).Bound ∧ (κ i).ell ≤ ℓ) →
  ∀ (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ),
    IsQueryBoundP P (· matches .inr _) q →
    letI : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) :=
      UniformAnswerMeasure.ofFiniteNonempty _
    Pr{let b ← starVerifyRun S P}[b = true] - (d * (q + m) * ℓ : ℝ≥0∞) / Fintype.card Chal ≤
      Pr{let r ← socketExtractor S (fun i => (κ i).compat) P q}[∃ o π₂, r.1 = some (o, π₂) ∧
        S.ok o = true ∧ CompatPairs S κ o π₂]

/-- **(C′) Cost**: at most `1 + d(q+m)·ℓ` complete runs in expectation. -/
def socketExtractorCostStatement (S : StarSetting m Stmt Proof Commit H Chal Out)
    (κ : (i : Fin m) → PairSlot Chal) (d ℓ : ℕ) : Prop :=
  HashMult S d → (∀ i, (κ i).Bound ∧ (κ i).ell ≤ ℓ) →
  ∀ (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ),
    IsQueryBoundP P (· matches .inr _) q →
    expRuns (socketExtractor S (fun i => (κ i).compat) P q) ≤ 1 + (d * (q + m) * ℓ : ℝ≥0∞)

/-- (X′) at `d = m` (no multiplicity hypothesis; `Star.hashMultCard`). -/
def socketExtractionCardStatement (S : StarSetting m Stmt Proof Commit H Chal Out)
    (κ : (i : Fin m) → PairSlot Chal) (ℓ : ℕ) : Prop :=
  (∀ i, (κ i).Bound ∧ (κ i).ell ≤ ℓ) →
  ∀ (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ),
    IsQueryBoundP P (· matches .inr _) q →
    letI : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) :=
      UniformAnswerMeasure.ofFiniteNonempty _
    Pr{let b ← starVerifyRun S P}[b = true] - (m * (q + m) * ℓ : ℝ≥0∞) / Fintype.card Chal ≤
      Pr{let r ← socketExtractor S (fun i => (κ i).compat) P q}[∃ o π₂, r.1 = some (o, π₂) ∧
        S.ok o = true ∧ CompatPairs S κ o π₂]

/-- (C′) at `d = m`. -/
def socketExtractorCostCardStatement (S : StarSetting m Stmt Proof Commit H Chal Out)
    (κ : (i : Fin m) → PairSlot Chal) (ℓ : ℕ) : Prop :=
  (∀ i, (κ i).Bound ∧ (κ i).ell ≤ ℓ) →
  ∀ (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ),
    IsQueryBoundP P (· matches .inr _) q →
    expRuns (socketExtractor S (fun i => (κ i).compat) P q) ≤ 1 + (m * (q + m) * ℓ : ℝ≥0∞)

/-- **(S′) Soundness of the outputs**: every output has `ok` and compatible pairs. -/
def socketExtractorSoundStatement (S : StarSetting m Stmt Proof Commit H Chal Out)
    (κ : (i : Fin m) → PairSlot Chal) : Prop :=
  ∀ (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ) o π₂ n,
    (some (o, π₂), n) ∈ support (socketExtractor S (fun i => (κ i).compat) P q) →
      S.ok o = true ∧ CompatPairs S κ o π₂

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L P : ℕ}
  {Stmt Proof Commit : Fin (P + 1) → Type}
  {S : StarSetting (P + 1) Stmt Proof Commit H Chal Out} {I : Issuer F G L}

/-- **(J) The joint meaning** (deterministic): with the core's soundness, every plugin's
soundness and the wiring, an accepted output under `pk k` with compatible pairs has the joint
conclusion for `k`. -/
def jointMeaningStatement (X : PairSocket F G L P S I) : Prop :=
  X.CoreSound → X.PlugSound → X.Wired →
  ∀ (k : I.K) (o : Out) (π₂ : (i : Fin (P + 1)) → Proof i), S.ok o = true →
    X.pkOf (S.stmt 0 o) = I.pk k → CompatPairs S X.slot o π₂ → X.JointConclusion k o π₂

/-- **(S2) The joint extraction for the pair slots** (top). -/
def s2PairStatement (X : PairSocket F G L P S I) (d ℓ : ℕ) : Prop :=
  HashMult S d → (∀ i, (X.slot i).Bound ∧ (X.slot i).ell ≤ ℓ) → X.CoreSound → X.PlugSound →
  X.Wired →
  ∀ (k : I.K) (Pv : OracleComp (ProverSpec H Chal) Out) (q : ℕ),
    IsQueryBoundP Pv (· matches .inr _) q →
    letI : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) :=
      UniformAnswerMeasure.ofFiniteNonempty _
    Pr{let b ← starVerifyRun S Pv}[b = true] -
        (d * (q + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal ≤
      Pr{let r ← socketExtractor S (fun i => (X.slot i).compat) Pv q}[∃ o π₂,
        r.1 = some (o, π₂) ∧ S.ok o = true ∧
          (X.pkOf (S.stmt 0 o) = I.pk k → X.JointConclusion k o π₂)]

end Socket
