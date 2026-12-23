-- Adapted from PSFamilyRecovery. See NOTICE for the original copyright.
-- SPDX-License-Identifier: Apache-2.0
import Applications.PS.Family

/-! Specialization of PSFamilyRecovery using the independently qualified native interfaces. -/
namespace DeviceBinding.PSDatePm.Config

open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {L N D k : ℕ} {Msg : Type} (C : Config L N D k Msg)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})

local notation "X" => C.pair e
variable {Nonce : Type} (encode : Nonce → Octets)
local notation "B" => (C.binds encode)
local notation "R" => C.relation e
local notation "J" => C.toConfig.signer e base
variable [DecidableEq (Address GT L N D)] [Fintype Nonce] [SampleableType Nonce]
  [Inhabited Msg] [DecidableEq Msg]
  (A : UnfAdv (Address GT L N D) FieldWord BlsG1 BlsG1 Msg Nonce
    (Family.Decorated 2 (Packet L N D k Msg)) (PS.Public BlsG2 L) L)
  (q₁ q₂ : ℕ)

theorem recoveryFromSpec (s : ℕ)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (inj : Function.Injective encode)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    ((fun z => z.1.1) <$> (X).onlineRetained J A q₂ =ᵈ (X).onlineOriginal J A) ∧
    Pr{let z ← (X).onlineRetained J A q₂}[(X).Accepted B z.1.1 ∧ ¬ C.Recovered e encode z.1] ≤
      (3 * q₁ : ℝ≥0∞) / Fintype.card Nonce +
        ((q₂ + 3) * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord + (X).onlineScans J A q₂ ∧
    expRuns ((X).onlineRetained J A q₂) ≤ (q₂ : ℝ≥0∞) + 4 := by
  have law := Blocks.online (X) J A q₂ s hs R (C.implements e)
    (C.shape e) B (fun _ => 1) (C.oneNonce encode inj)
    (C.mult e) (ℓ := BbsDate.ell) (fun _ => ⟨BbsDate.slot_bound,le_rfl⟩)
    (Applications.PS.installation C e).1 (Applications.PS.installation C e).2.1 (Applications.PS.installation C e).2.2 q₁
    (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ pk))
    (fun st n => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hq₂ st n))
  refine ⟨law.1,?_,?_⟩
  · refine (prEvent_mono _ _ _ (fun z h =>
      ⟨h.1,fun ok => h.2 (C.decoded e encode h.1 ok)⟩)).trans (law.2.1.trans (le_of_eq ?_))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num [mul_comm (q₁ : ℝ≥0∞)]
  · exact law.2.2.trans (le_of_eq (by push_cast; ring))

end DeviceBinding.PSDatePm.Config
