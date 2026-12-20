-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Unforge.Restrict

/-! # First locally accepting alternative for pair slots

`Star.starCore` samples the uniform centre and performs one complete base run.
It uses `Star.poolRound` to sample without replacement, stopping at the first
locally accepting rerun at the original position of each proof. Compatibility
is checked on the retained answers, with no second search. W is used only
to score the original presentation. The experiment counts complete runs.
-/

open OracleComp OracleSpec ENNReal Rewinding

namespace Socket.FirstAccepting

open Star

variable {m n : ℕ} {Chal α : Type}

abbrev Trace (m n : ℕ) (Chal α : Type) :=
  (Fin n → Chal) × α × (Fin m → Chal × α)

def keep (idx : Fin m → α → Option (Fin n)) (compat : Fin m → Chal → Chal → Bool)
    (r : Trace m n Chal α) : Bool :=
  (List.finRange m).all fun i => (idx i r.2.1).any fun j => compat i (r.1 j) (r.2.2 i).1

variable [DecidableEq Chal] [Fintype Chal] [SampleableType Chal]

noncomputable def core (acc : (Fin n → Chal) → α → Bool)
    (idx : Fin m → α → Option (Fin n)) (ver : Fin m → α → Chal → Bool)
    (compat : Fin m → Chal → Chal → Bool) :
    OracleComp (LookupSpec n Chal α) (Option (Trace m n Chal α)) :=
  (fun r => r.filter (keep idx compat)) <$> starCore acc idx ver

noncomputable def table (T : (Fin n → Chal) → α) (acc : (Fin n → Chal) → α → Bool)
    (idx : Fin m → α → Option (Fin n)) (ver : Fin m → α → Chal → Bool)
    (compat : Fin m → Chal → Chal → Bool) :=
  (simulateQ (coins (S := ℕ) + counted T) (core acc idx ver compat)).run 0

/-- Every fixed table. The acceptance and loss refer to the same uniform centre law.
The support clause identifies the actual first run and each retained replay. -/
noncomputable def tableStatement : Prop :=
  ∀ (m n d ℓ : ℕ) {α : Type} (T : (Fin n → Chal) → α)
    (acc : (Fin n → Chal) → α → Bool) (idx : Fin m → α → Option (Fin n))
    (ver : Fin m → α → Chal → Bool) (compat : Fin m → Chal → Chal → Bool)
    (W : α → Prop),
    (∀ i c, compat i c c = false ∧ (Finset.univ.filter fun x => compat i c x = false).card ≤ ℓ) →
    (∀ c, acc c (T c) = true → ∀ i, ∃ j, idx i (T c) = some j ∧ ver i (T c) (c j) = true) →
    PosMult T idx d →
    let experiment := table T acc idx ver compat
    (Pr{let c ← $ᵗ (Fin n → Chal)}[acc c (T c) = true ∧ W (T c)] -
      (d * n * ℓ : ℝ≥0∞) / Fintype.card Chal ≤
      Pr{let z ← experiment}[∃ r, z.1 = some r ∧ W r.2.1]) ∧
    expRuns experiment ≤ 1 + (d * n : ℝ≥0∞) ∧
    (∀ r k, (some r, k) ∈ support experiment →
      r.2.1 = T r.1 ∧ acc r.1 r.2.1 = true ∧ ∀ i, ∃ j,
        idx i r.2.1 = some j ∧ compat i (r.1 j) (r.2.2 i).1 = true ∧
        (r.2.2 i).2 = T (Function.update r.1 j (r.2.2 i).1) ∧
        idx i (r.2.2 i).2 = some j ∧ ver i (r.2.2 i).2 (r.2.2 i).1 = true)

variable {Stmt Proof Commit : Fin m → Type} {H Out : Type}

noncomputable def alg (S : StarSetting m Stmt Proof Commit H Chal Out)
    (κ : (i : Fin m) → PairSlot Chal) (q : ℕ) :
    OracleComp (LookupSpec (q+m) Chal (RunOut m q Out)) (Option (Out × ((i : Fin m) → Proof i))) :=
  Option.map (algOut S) <$> core (accRun S) (fun i r => r.idx i)
    (verRun S) (fun i => (κ i).compat)

/-- The replay algorithm depends on the public setting, slots and query budget.
The reset policy alone runs the adversarial computation. -/
noncomputable def extract [DecidableEq H] [Inhabited Chal]
    (S : StarSetting m Stmt Proof Commit H Chal Out) (κ : (i : Fin m) → PairSlot Chal)
    (q : ℕ) (P : OracleComp (ProverSpec H Chal) Out) :=
  fixedTape.attempt (posRun S P q) (alg S κ q)

/-- Every realizable replay table, before averaging over the frozen prover coins.
The centre is still uniform. Epsilon on the left uses this very table. -/
noncomputable def replayStatement [DecidableEq H] [Inhabited Chal]
    (S : StarSetting m Stmt Proof Commit H Chal Out) (κ : (i : Fin m) → PairSlot Chal)
    (d ℓ : ℕ) : Prop :=
  HashMult S d → (∀ i, (κ i).Bound ∧ (κ i).ell ≤ ℓ) →
  ∀ (q : ℕ) (P : OracleComp (ProverSpec H Chal) Out),
    IsQueryBoundP P (· matches .inr _) q → ∀ W : Out → Prop,
    ∀ F ∈ support (fixedTape.eagerTable (posRun S P q)),
    let experiment := table F (accRun S) (fun i r => r.idx i) (verRun S) (fun i => (κ i).compat)
    (Pr{let c ← $ᵗ (Fin (q + m) → Chal)}[accRun S c (F c) = true ∧ W (F c).out] -
      (d * (q + m) * ℓ : ℝ≥0∞) / Fintype.card Chal ≤
      Pr{let z ← experiment}[∃ r, z.1 = some r ∧ r.2.1 = F r.1 ∧ S.ok r.2.1.out = true ∧
        W r.2.1.out ∧ CompatPairs S κ r.2.1.out (fun i => S.proof i (r.2.2 i).2.out)]) ∧
    expRuns experiment ≤ 1 + (d * (q + m) : ℝ≥0∞)

noncomputable def pairStatement [DecidableEq H] [Inhabited Chal]
    (S : StarSetting m Stmt Proof Commit H Chal Out) (κ : (i : Fin m) → PairSlot Chal)
    (d ℓ : ℕ) : Prop :=
  HashMult S d → (∀ i, (κ i).Bound ∧ (κ i).ell ≤ ℓ) →
  ∀ (q : ℕ) (P : OracleComp (ProverSpec H Chal) Out),
    IsQueryBoundP P (· matches .inr _) q → ∀ W : Out → Prop,
    letI : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) :=
      UniformAnswerMeasure.ofFiniteNonempty _
    let experiment := extract S κ q P
    (Pr{let b ← starVerifyRun (restrictS S W) P}[b = true] -
      (d * (q + m) * ℓ : ℝ≥0∞) / Fintype.card Chal ≤
      Pr{let z ← experiment}[∃ o π₂, z.1 = some (o, π₂) ∧
        S.ok o = true ∧ W o ∧ CompatPairs S κ o π₂]) ∧
    expRuns experiment ≤ 1 + (d * (q + m) : ℝ≥0∞)

end Socket.FirstAccepting
