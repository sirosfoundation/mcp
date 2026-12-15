-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.ProjectionTapeKnowledge
import Socket.Credential.AdaptiveSession

/-! # Statistical reconstruction of a projected prover tape -/

namespace Socket.Credential.Disclosure.Abstract.Tape

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G PK A Context T Z : Type} {L N P : ℕ}
    (X : Request F PK A Context L N P) (c : Commitment F R U G)
    {S Y : Fin (P+1) → Type}
    (d : System (R := R) (G := G) (U := U) X S Y)
    (b : Prover U G PK T N S Y) (i : Fin (P+1))
    (p : ProjectionTape d.params i Z)

variable (r : OnTape X R U Z T S i)

/-- The input includes both the actual public tuple and the coins
seen by the challenged extractor. Averaging uses the original setup. -/
noncomputable def fee : ℝ≥0∞ :=
  Session.average c.setup fun u => distance (p.reconstructed u) (p.projected u)

theorem fee_le {ε : ℝ≥0∞}
    (h : ∀ u ∈ support c.setup, distance (p.reconstructed u) (p.projected u) ≤ ε) :
    fee X c d i p ≤ ε :=
  Session.average_le _ _ h

theorem view_distance :
    distance (observe X i <$> trial X c d b i (lift X d i p r))
      (challenged X c d b i p r) ≤ fee X c d i p := by
  let : MeasurableSpace (LocalView X R U G S Y i) := ⊤
  rw [local_eq]
  refine (measureETVDist_congr (trial_eq X c d b i p r) EvalDistEq.rfl).trans_le ?_
  have h := Session.weighted c.setup c.setup
    (fun u => p.reconstructed u >>= render X b i r u)
    (fun u => p.projected u >>= render X b i r u)
    (fun u => distance (p.reconstructed u) (p.projected u))
    (fun _ _ => Session.postprocess _ _ _)
  rw [Session.same,zero_add] at h
  exact h

theorem lift_error_le :
    error X c d b i (lift X d i p r) ≤ localError X c d b i p r + fee X c d i p := by
  let : MeasurableSpace (LocalView X R U G S Y i) := ⊤
  let a := observe X i <$> trial X c d b i (lift X d i p r)
  let a' := challenged X c d b i p r
  let event := badView X c d i
  have H := (measure_absDiff_apply_le_measureETVDist a a'
    (s := {v | event v}) MeasurableSet.of_discrete).trans (view_distance X c d b i p r)
  rw [← prEvent_eq_evalDist_of_discrete a event,
      ← prEvent_eq_evalDist_of_discrete a' event] at H
  have h := (ENNReal.absDiff_le_iff.mp H).1
  unfold a at h
  rw [prEvent_map] at h
  exact h

variable [DecidableEq F]

/-- Every local reader may examine the entire tape used by its projected
prover. Approximate public reconstruction costs one statistical loss
per projection. The original experiment is left unchanged. -/
theorem composeApprox {W : Fin (P+1) → Type} (a : ∀ j, ProjectionTape d.params j (W j))
    (loss : Fin (P+1) → ℝ≥0∞)
    (localProofs : ∀ j, ∃ E : OnTape X R U (W j) T S j,
      localError X c d b j (a j) E ≤ loss j) :
    ∃ E : ∀ j, OnTape X R U (W j) T S j,
      let e : Readers X R U T S := fun j => lift X d j (a j) (E j)
      (Prod.fst <$> joint X c d b e =ᵈ original X c d b) ∧
        Pr{let z ← joint X c d b e}[accepts X d z.1 ∧
          ¬ Returned X c z.1.common z.1.key z.1.vector z.2] ≤
          (∑ j, (loss j + fee X c d j (a j))) + bindingAdvantage X c d b e := by
  choose E ok using localProofs
  let e : Readers X R U T S := fun j => lift X d j (a j) (E j)
  obtain ⟨marginal,fail⟩ := knowledge X c d b e
  refine ⟨E,marginal,fail.trans (add_le_add (Finset.sum_le_sum ?_) le_rfl)⟩
  intro j _
  exact (lift_error_le X c d b j (a j) (E j)).trans (add_le_add (ok j) le_rfl)

end Socket.Credential.Disclosure.Abstract.Tape
