-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MachineScans

/-! # Coupling arbitrary decisions in the private-state games

The event may inspect the original sampled key, successful log, nonce, exact
extractor return and run counter. Both directions use the same overflow.
-/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Pair
open Star

variable {F G Msg H Chal Out : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Nonce R₁ R₂ T : Type} [SampleableType Nonce]
variable (X : Pair I G Msg S) (J : Machine I R₁ R₂ T)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) (q₂ : ℕ)


open Socket.FirstAccepting.RunLimit

variable (limit : ℕ)

theorem machineScore {d : ℕ} (hd : HashMult S d) (positive : 0 < limit)
    (score : (I.Key × List (Fin L → Msg) × Nonce × ExtOut Out Proof) × ℕ → Prop) :
    (Pr{let z ← X.machineRecovery J A q₂}[score z] ≤
      Pr{let z ← X.machineLimited J A q₂ limit}[score z] +
      (1 + (d * (q₂ + (P + 1)) : ℝ≥0∞)) / (limit : ℝ≥0∞)) ∧
    (Pr{let z ← X.machineLimited J A q₂ limit}[score z] ≤
      Pr{let z ← X.machineRecovery J A q₂}[score z] +
      (1 + (d * (q₂ + (P + 1)) : ℝ≥0∞)) / (limit : ℝ≥0∞)) := by
  have tail := (count_tail (X.machineRetained J A q₂) limit positive).trans
    (ENNReal.div_le_div_right (X.machineCost J A q₂ hd) _)
  rw [(X.machineLimited_law J A q₂ limit).prEvent_eq,← X.machineRetained_extractor J A q₂,
    prEvent_map,prEvent_map,prEvent_map]
  constructor <;>
    refine le_trans (prEvent_mono _ _ _ ?_) ((prEvent_or_le _ _ _).trans (add_le_add le_rfl tail)) <;>
    intro z win <;> by_cases over : limit < z.2
  · exact Or.inr over
  · exact Or.inl (by simpa only [truncate,ite_eq_right over] using win)
  · exact Or.inr over
  · exact Or.inl (by simpa only [truncate,ite_eq_right over] using win)

variable [Field F] [AddCommGroup G] [Module F G] [Inhabited Msg]

theorem machineResidual_le {d : ℕ} (hd : HashMult S d) (positive : 0 < limit)
    (binds : ∀ i, Stmt i → Nonce → Prop) (sound : X.Sound) (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁) :
    Pr{let z ← X.machineRecovery J A q₂}[X.Miss binds z.1] ≤ X.machineLimitedTerms J A q₂ limit +
      (1 + (d * (q₂ + (P + 1)) : ℝ≥0∞)) / (limit : ℝ≥0∞) :=
  (X.machineScore J A q₂ limit hd positive (fun z => X.Miss binds z.1)).1.trans
    (add_le_add (X.machineLimitedMiss_le J A q₂ limit binds sound q₁ hq₁) le_rfl)

end Socket.Credential.Pair
