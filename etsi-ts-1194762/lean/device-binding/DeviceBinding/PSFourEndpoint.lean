-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOriginal

/-! # One PS credential and three plugins on the original raw game

The challenge space, address discipline, fresh signing and nonce law
are explicit. The comparisons are logical. Both device challenge
profiles are included. Total time, deployment and device participation
require further arguments. -/

namespace DeviceBinding.PSFour.Setup

open Star Socket Socket.Credential AcceptedTranscript CanonicalFourSlot OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

variable {L N D k limbs : ℕ} {Msg Tom : Type} {cfg : TransferConfig}
    (S : Setup L N D k limbs Msg Tom cfg) {profile : Profile}
variable [AddCommGroup Tom] [Module TomScalar Tom]
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc
local notation "Decor" => S.Output (profile := profile)
variable (base : {b : BlsG1 // b ≠ 0}) {Nonce : Type} (encode : Nonce → Octets)
local notation "X" => S.pair (profile := profile) e
local notation "B" => (S.binds encode)
local notation "J" => S.C.toConfig.signer e base
variable [DecidableEq (Address GT L N D)] [SampleableType Nonce]
  (A : UnfAdv (Address GT L N D) (MixedChallenge profile limbs cfg.reps cfg.bc)
    BlsG1 BlsG1 Msg Nonce S.Packet (PS.Public BlsG2 L) L)
local notation "AD" => Decoration.client (S.keys e) A
local notation "Raw" => Decoration.play (S.pair (profile := profile) e)
  (S.C.toConfig.signer e base) (S.keys e) A
variable [Fintype Nonce] [DecidableEq Tom] [Inhabited Msg] [DecidableEq Msg]
    (q₁ q₂ s : ℕ)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (inj : Function.Injective encode)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂)

include hs inj hq₁ hq₂

/-- The original game keeps its complete law, including rejections. The
four extra reads belong to the derived client and its reductions. -/
theorem originalRecovery :
    ((fun z => S.forget z.1.1) <$> (X).onlineRetained J AD (q₂+4) =ᵈ Raw) ∧
    Pr{let z ← (X).onlineRetained J AD (q₂+4)}[
      S.AcceptsPacket e encode (S.forget z.1.1) ∧ ¬ S.Recovered e encode z.1] ≤
      (4 * q₁ : ℝ≥0∞) / Fintype.card Nonce +
        ((q₂ + 8) * fourEll profile limbs cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card Answer +
        (X).onlineScans J AD (q₂+4) ∧
    expRuns ((X).onlineRetained J AD (q₂+4)) ≤ (q₂ : ℝ≥0∞) + 9 := by
  obtain ⟨eq,fail,cost⟩ := S.recovery e base encode AD q₁ (q₂+4) s hs inj
    (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ pk))
    (fun st n => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp
      (Decoration.calls (S.keys e) A q₂
        (fun u v => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hq₂ u v)) st n))
  obtain ⟨raw,agree⟩ := S.carry e base encode A
    ((X).onlineRetained J AD (q₂+4)) (fun z => z.1.1) eq
  refine ⟨raw,?_,cost.trans (le_of_eq ?_)⟩
  · refine (prEvent_mono_of_support _ _ _ ?_).trans (fail.trans (le_of_eq ?_))
    · exact fun z hz h => ⟨(agree z hz).mpr h.1,h.2⟩
    · rw [show (↑(q₂+4 : ℕ) + 4 : ℝ≥0∞) = q₂ + 8 by push_cast; ring]
      rfl
  · push_cast
    ring

/-- Limit the extraction and the reporting clients together. The
stopped experiment keeps the same original responses and charges a
single tail allowance for the joint failure event. -/
theorem originalCapped (n : ℕ) :
    ((fun z => S.forget z.1.1) <$> (X).onlineCapped J AD (q₂+4) n =ᵈ Raw) ∧
    Pr{let z ← (X).onlineCapped J AD (q₂+4) n}[
      S.AcceptsPacket e encode (S.forget z.1.1) ∧ ¬ S.Recovered e encode z.1] ≤
      (4 * q₁ : ℝ≥0∞) / Fintype.card Nonce +
        ((q₂ + 8) * fourEll profile limbs cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card Answer +
        ((X).onlineLimitedScans J AD (q₂+4) (n+1) + ((q₂ : ℝ≥0∞) + 9) / ((n+1 : ℕ) : ℝ≥0∞)) ∧
    (∀ z ∈ support ((X).onlineCapped J AD (q₂+4) n), z.2 ≤ n+1) := by
  obtain ⟨eq,fail,cost⟩ := S.capped e base encode AD q₁ (q₂+4) s n hs inj
    (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ pk))
    (fun st n => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp
      (Decoration.calls (S.keys e) A q₂
        (fun u v => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hq₂ u v)) st n))
  obtain ⟨raw,agree⟩ := S.carry e base encode A
    ((X).onlineCapped J AD (q₂+4) n) (fun z => z.1.1) eq
  refine ⟨raw,(prEvent_mono_of_support _ _ _ ?_).trans (fail.trans (le_of_eq ?_)),cost⟩
  · exact fun z hz h => ⟨(agree z hz).mpr h.1,h.2⟩
  · rw [show (↑(q₂+4 : ℕ) + 4 : ℝ≥0∞) = q₂ + 8 by push_cast; ring,
        show (↑(q₂+4 : ℕ) + 5 : ℝ≥0∞) = q₂ + 9 by push_cast; ring]
    rfl

end DeviceBinding.PSFour.Setup
