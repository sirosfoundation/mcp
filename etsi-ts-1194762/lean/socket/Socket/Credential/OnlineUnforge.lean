-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.OnlinePublic
import Socket.Credential.MachineUnforge

/-! # Public joint recovery with fresh signing randomness and stopped clients -/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Pair
open Star

variable {F G Msg H Chal Out : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Nonce R₁ R₂ T : Type} [SampleableType Nonce]
variable (X : Pair I G Msg S) (J : FreshSigner I R₁ R₂ T)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) (q₂ : ℕ)



variable [Field F] [AddCommGroup G] [Module F G] [Inhabited Msg] [Fintype Nonce]
  [DecidableEq F] [DecidableEq G] [DecidableEq Msg]
variable (s : ℕ) (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
local notation "Tape" => J.install s
include hs

theorem onlineUnforge (binds : ∀ i, Stmt i → Nonce → Prop)
    (ν : Fin (P+1) → ℕ) (hν : NonceBound binds ν)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ ℓ)
    (sound : X.Sound) (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    Pr{let z ← X.onlineOriginal J A}[X.Win binds z] ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal + X.onlineScans J A q₂ := by
  rw [← (X.onlineOriginal_law J A s hs).prEvent_eq,← X.onlineScans_eq J A q₂ s hs,
    X.machineScans_eq Tape A q₂]
  exact X.machineUnforge Tape A q₂ binds ν hν hd hκ sound q₁ hq₁ hq₂

theorem onlineUnforgeCapped (n : ℕ) (binds : ∀ i, Stmt i → Nonce → Prop)
    (ν : Fin (P+1) → ℕ) (hν : NonceBound binds ν)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ ℓ)
    (sound : X.Sound) (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    Pr{let z ← X.onlineOriginal J A}[X.Win binds z] ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal + (X.onlineLimitedScans J A q₂ (n+1) +
          (1 + (d * (q₂ + (P + 1)) : ℝ≥0∞)) / ((n+1 : ℕ) : ℝ≥0∞)) := by
  rw [← (X.onlineOriginal_law J A s hs).prEvent_eq,← X.onlineLimitedScans_eq J A q₂ (n+1) s hs,
    X.machineLimitedScans_eq Tape A q₂ (n+1)]
  exact X.machineUnforgeCapped Tape A q₂ n binds ν hν hd hκ sound q₁ hq₁ hq₂

end Socket.Credential.Pair
