-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.KnowledgeBits

/-! # A sufficient local hypothesis on actual uniform bit strings

The extractor is selected for the prover, before the challenge. Both
algorithms take the same uniform string of the chosen length. The
extractor may use additional independent randomness. -/

namespace Socket.Credential.Individual.BitTape

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {S X Y W T : Type}
    (f : Task Unit S X Y W) (b : Prover Unit S X Y T)

abbrev Algorithm (S X Y : Type) (n : ℕ) := S → Bits n → X × Y
abbrev Output (S W : Type) (n : ℕ) := S → Bits n → ProbComp (Option W)

def prover {n : ℕ} (a : Algorithm S X Y n) : Prover Unit S X Y (Bits n) :=
  ⟨$ᵗ Bits n,fun _ => a⟩

def extractor {n : ℕ} (r : Output S W n) : Extractor Unit S (Bits n) W := fun _ => r

structure Class (S X Y W : Type) where
  client : ∀ n, Algorithm S X Y n → Prop
  reader : ∀ n, Algorithm S X Y n → Output S W n → Prop

variable (a : Class S X Y W)

def Knowledge (ε : ℝ≥0∞) : Prop :=
  ∀ n p, a.client n p → ∃ e, a.reader n p e ∧
    f.error (pure ()) (prover p) (extractor e) ≤ ε

def run (k : Code T) : Algorithm S X Y k.length :=
  fun s z => b.choose () s (k.encode z)

variable (rules : Admissible Unit S X Y W)

/-- Closure includes both the encoding program and the procedure
recovering the reader's input using the original structured tape. -/
structure Realized (ζ : ℝ≥0∞) : Prop where
  representation : ∀ T p, rules.prover T p → ∃ k : Code T,
    a.client _ (run p k) ∧ fee k p.coins ≤ ζ ∧
    ∀ e, a.reader _ (run p k) e → rules.reader _ p (read k (extractor e))

theorem lift (ε ζ : ℝ≥0∞) (sec : Knowledge f a ε)
    (ok : Realized a rules ζ) :
    f.Knowledge (pure ()) rules (ε + ζ) := by
  intro T p hp
  obtain ⟨k,admitted,small,rulesOk⟩ := ok.representation T p hp
  obtain ⟨e,he,bound⟩ := sec _ _ admitted
  exact ⟨_,rulesOk e he,
    (error f p k (extractor e)).trans (add_le_add bound small)⟩

theorem lossless (ε : ℝ≥0∞) (sec : Knowledge f a ε) (ok : Realized a rules 0) :
    f.Knowledge (pure ()) rules ε := by
  simpa only [add_zero] using lift f a rules ε 0 sec ok

end Socket.Credential.Individual.BitTape
