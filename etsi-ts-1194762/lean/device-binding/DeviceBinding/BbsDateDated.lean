-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsDateCoordinate

namespace DeviceBinding.BbsDate.Config
open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {L N : ℕ} {Msg : Type} (C : Config L N Msg)
  {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (pair : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  {K : Type} (sample : ProbComp K) (key : K → ConfiguredBbsSigningKey C.setup)
  (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
  (nd : ∀ a, pair a C.setup.bp2 = 0 → a = 0)

local notation "Output" => Packet L N Msg
local notation "I" => C.setup.issuerModel sample key sign
local notation "V" => C.ports pair
local notation "S" => setting V C.check


local notation "B" => C.bbs pair sample key sign nd
local notation "X" => socket V C.check C.pg B (C.plugin pair)
local notation "Disc" => (fun z : Decorated Output => Packet.disclosed (Prod.fst z))
local notation "Y" => Bbs.adapter X C.encode C.admits Disc

variable {Nonce : Type} [Fintype Nonce] [SampleableType Nonce] [Inhabited Msg] [DecidableEq Msg]
  (encode : Nonce → Octets)
  (A : UnfAdv Addresses FieldWord BLSScalar BlsG1 Msg Nonce (Decorated (Packet L N Msg))
    (ConfiguredBbsPublicKey C.setup) L) (q₁ q₂ : ℕ)

local notation "R" => C.relation pair sample key sign nd
local notation "Binds" => C.binds pair encode
local notation "J" => BbsDraw.signer X

local notation "DatedReturn" => Dated C pair sample key sign nd encode

theorem independentRecoveryDated (s : ℕ)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s) (inj : Function.Injective encode)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    ((fun z => z.1.1) <$> (Y).onlineRetained J A q₂ =ᵈ (Y).onlineOriginal J A) ∧
    Pr{let z ← (Y).onlineRetained J A q₂}[(Y).Accepted Binds z.1.1 ∧ ¬ ((Y).PublicExplanation R z.1 ∧ DatedReturn z.1)] ≤
      (2 * q₁ : ℝ≥0∞) / Fintype.card Nonce +
        ((q₂ + 2) * ell : ℝ≥0∞) / Fintype.card FieldWord + (Y).onlineScans J A q₂ ∧
    expRuns ((Y).onlineRetained J A q₂) ≤ (q₂ : ℝ≥0∞) + 3 := by
  obtain ⟨eq,fail,cost⟩ := C.independentRecovery pair sample key sign nd encode A q₁ q₂ s hs inj hq₁ hq₂
  exact ⟨eq,(prEvent_mono _ _ _ (fun z hz =>
    ⟨hz.1,fun v => hz.2 ⟨v,C.dated pair sample key sign nd encode hz.1 v⟩⟩)).trans fail,cost⟩

theorem cappedIndependentRecoveryDated (n : ℕ) (s : ℕ)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s) (inj : Function.Injective encode)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    ((fun z => z.1.1) <$> (Y).onlineCapped J A q₂ n =ᵈ (Y).onlineOriginal J A) ∧
    Pr{let z ← (Y).onlineCapped J A q₂ n}[(Y).Accepted Binds z.1.1 ∧ ¬ ((Y).PublicExplanation R z.1 ∧ DatedReturn z.1)] ≤
      (2 * q₁ : ℝ≥0∞) / Fintype.card Nonce +
        ((q₂ + 2) * ell : ℝ≥0∞) / Fintype.card FieldWord + ((Y).onlineLimitedScans J A q₂ (n+1) +
          ((q₂ : ℝ≥0∞) + 3) / ((n+1 : ℕ) : ℝ≥0∞)) ∧
    (∀ z ∈ support ((Y).onlineCapped J A q₂ n), z.2 ≤ n+1) := by
  obtain ⟨eq,fail,cost⟩ := C.cappedIndependentRecovery pair sample key sign nd encode A q₁ q₂ n s hs inj hq₁ hq₂
  exact ⟨eq,(prEvent_mono _ _ _ (fun z hz =>
    ⟨hz.1,fun v => hz.2 ⟨v,C.dated pair sample key sign nd encode hz.1 v⟩⟩)).trans fail,cost⟩

end DeviceBinding.BbsDate.Config
