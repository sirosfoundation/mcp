-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.ReaderFactor

/-! # Two ways to reuse knowledge proved for literal uniform bits

For each eligible local reader we may reconstruct its tape, or
implement its output distribution from the generated state. The
second choice needs only the law of that state. Eligibility of
the resulting procedure is required in both cases. -/

namespace Socket.Credential.Individual.BitTape

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {S X Y W T : Type}
    (f : Task Unit S X Y W) (p : Prover Unit S X Y T) (k : Code T)
    (a : Class S X Y W) (ok : Extractor Unit S T W → Prop)

def Factors (r : Output S W k.length) (e : Extractor Unit S T W) : Prop :=
  ∀ s z, r s z =ᵈ e () s (k.encode z)

theorem factor_error (r : Output S W k.length) (e : Extractor Unit S T W)
    (h : Factors k r e) :
    f.error (pure ()) p e ≤
      f.error (pure ()) (prover (run p k)) (extractor r) + sampleFee k p.coins := by
  have H : f.trial (pure ()) (bits p k) (extractor (fromState k e)) =ᵈ
      f.trial (pure ()) (bits p k) (extractor r) := by
    simp only [Task.trial,pure_bind]
    refine EvalDistEq.bind_right _ fun s => EvalDistEq.bind_right _ fun z => ?_
    exact EvalDistEq.bind_left (h s z).symm _
  exact (sample_error f p k e).trans_eq (congrArg (· + sampleFee k p.coins)
    (H.prEvent_eq (f.bad (bits p k))))

def Transfer (ζ : ℝ≥0∞) : Prop :=
  ∀ r, a.reader k.length (run p k) r →
    (fee k p.coins ≤ ζ ∧ ok (read k (extractor r))) ∨
    (sampleFee k p.coins ≤ ζ ∧ ∃ e, ok e ∧ Factors k r e)

theorem restoreTransfer (ζ : ℝ≥0∞) (cost : fee k p.coins ≤ ζ)
    (allowed : ∀ r, a.reader k.length (run p k) r → ok (read k (extractor r))) :
    Transfer p k a ok ζ :=
  fun r hr => Or.inl ⟨cost,allowed r hr⟩

theorem stateTransfer (ζ : ℝ≥0∞) (cost : sampleFee k p.coins ≤ ζ)
    (allowed : ∀ r, a.reader k.length (run p k) r → ∃ e, ok e ∧ Factors k r e) :
    Transfer p k a ok ζ :=
  fun r hr => Or.inr ⟨cost,allowed r hr⟩

theorem transfer (ε ζ : ℝ≥0∞)
    (know : Knowledge f a ε)
    (allowed : a.client _ (run p k))
    (close : Transfer p k a ok ζ) :
    ∃ e, ok e ∧ f.error (pure ()) p e ≤ ε + ζ := by
  obtain ⟨r, hr, h⟩ := know _ _ allowed
  rcases close r hr with ⟨cost,good⟩|⟨cost,e,good,fact⟩
  · exact ⟨_,good,(error f p k (extractor r)).trans (add_le_add h cost)⟩
  · exact ⟨_,good,(factor_error f p k r e fact).trans (add_le_add h cost)⟩

end Socket.Credential.Individual.BitTape
