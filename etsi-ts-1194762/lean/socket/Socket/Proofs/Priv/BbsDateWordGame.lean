-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.BbsDateWordHolder

/-! # The 48-octet sampler bound through adaptive holder calls -/

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational

namespace Socket.BbsDate.Profile

variable {F G G₂ : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  {u n : ℕ} [SampleableType F] [DecidableEq (Address F G G₂ u n)]

/-- A holder oracle called with a credential selects fresh words using the indicated sampler. -/
noncomputable def holderWordImpl (P : Parameters F G G₂ u n)
    {r : ℕ} [NeZero r] (codec : Fin r ≃ F) (draw : ProbComp (Fin r)) :
    QueryImpl ((Credential F G u n) →ₒ Option (Output F G u n))
      (StateT (Cache (Address F G G₂ u n) F) ProbComp) :=
  fun cred => holderWordRun P cred codec draw

set_option exponentiation.threshold 512 in
/-- Adaptive holder calls contribute their complete scalar-tape budget, including the shared
commitment and four possible BBS attempts. Direct random-oracle queries are identical in
the two experiments. -/
theorem holder48octets_adaptive_tv {A : Type} (P : Parameters F G G₂ u n)
    {r : ℕ} [NeZero r] (hr : r ≤ 2 ^ 256) (codec : Fin r ≃ F)
    (oa : OracleComp (unifSpec + (Address F G G₂ u n →ₒ F) +
      (Credential F G u n →ₒ Option (Output F G u n))) A)
    (q : ℕ) (hq : IsQueryBoundP oa (· matches .inr _) q) (σ : Cache (Address F G G₂ u n) F) :
    letI : MeasurableSpace (A × Cache (Address F G G₂ u n) F) := ⊤
    measureETVDist
      ((simulateQ (roImplWith (holderWordImpl P codec (wordResidue <$> ($ᵗ Fin (2 ^ 384))))) oa).run σ)
      ((simulateQ (roImplWith (holderWordImpl P codec ($ᵗ Fin r))) oa).run σ) ≤
      q * (scalarBudget u n * (2 ^ 128 : ℝ≥0∞)⁻¹) := by
  let : MeasurableSpace (A × Cache (Address F G G₂ u n) F) := ⊤
  refine measureETVDist_simulateQ_run_le_queryBoundP_mul _ _ (· matches .inr _)
    (fun t ht τ => ?_) (fun t ht τ => ?_) oa hq σ
  · rcases t with _ | cred
    · contradiction
    · simpa only [roImplWith, holderWordImpl, StateT.run] using holder48octets_tv P cred hr codec τ
  · rcases t with _ | _
    · rfl
    · exact (ht rfl).elim

end Socket.BbsDate.Profile
