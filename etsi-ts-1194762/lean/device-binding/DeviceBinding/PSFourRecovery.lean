-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourWitness
import Socket.Credential.OnlineCertified

/-! # Retained PS recovery with all three installed plugins

The typed prover includes the four answers in its output. Its phase-two
query budget includes any queries made to learn them. The fresh-signing
issuer games and the local reports in the sum refer to this precise
program. No concrete hardness or device signing-history claim is made. -/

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

variable [DecidableEq (Address GT L N D)] [Fintype Nonce] [SampleableType Nonce]
  [DecidableEq Tom] [Inhabited Msg] [DecidableEq Msg]
  (A : UnfAdv (Address GT L N D) (MixedChallenge profile limbs cfg.reps cfg.bc) BlsG1 BlsG1 Msg Nonce
    (S.Output (profile := profile)) (PS.Public BlsG2 L) L)
  (q₁ q₂ : ℕ)

theorem recovery (s : ℕ)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (inj : Function.Injective encode)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    ((fun z => z.1.1) <$> (X).onlineRetained J A q₂ =ᵈ (X).onlineOriginal J A) ∧
    Pr{let z ← (X).onlineRetained J A q₂}[(X).Accepted B z.1.1 ∧ ¬ S.Recovered e encode z.1] ≤
      (4 * q₁ : ℝ≥0∞) / Fintype.card Nonce +
        ((q₂ + 4) * fourEll profile limbs cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card Answer + (X).onlineScans J A q₂ ∧
    expRuns ((X).onlineRetained J A q₂) ≤ (q₂ : ℝ≥0∞) + 5 := by
  have law := (X).onlineCertified J A q₂ s hs B (fun _ => 1) (S.oneNonce encode inj)
    (S.mult e) (fourSlotBounds profile limbs cfg.reps cfg.bc)
    (S.sound e) q₁
    (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ pk))
    (fun st n => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hq₂ st n))
  refine ⟨law.1,?_,?_⟩
  · refine (prEvent_mono _ _ _ (fun z h =>
      ⟨h.1,fun ok => h.2 (S.decoded e encode h.1 ok)⟩)).trans (law.2.1.trans (le_of_eq ?_))
    have num : ((∑ _ : Fin (3+1), (1 : ℕ) : ℕ) : ℝ≥0∞) = 4 := by norm_num
    simp only [num,Nat.cast_one,one_mul,show ((3 : ℕ) : ℝ≥0∞) + 1 = 4 by norm_num,
      mul_comm (q₁ : ℝ≥0∞) 4]
  · exact law.2.2.trans (le_of_eq (by push_cast; ring))


/- Both reductions forward at most the pre-nonce issuance budget.
Stopping replay cannot introduce additional issuer calls. -/
omit [DecidableEq Tom] [Fintype Nonce] [Inhabited Msg] [DecidableEq Msg] in
theorem issuer_calls (s cap : ℕ)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (pk : PS.Public BlsG2 L) :
    IsQueryBoundP ((X).forger A q₂ pk) (fun q => q.isRight = true) s ∧
    IsQueryBoundP ((X).limitedMap A q₂ cap (X).authOut pk) (fun q => q.isRight = true) s :=
  ⟨((X).issuer_calls A q₂ s hs pk).1,(X).limitedMap_calls A q₂ cap (X).authOut pk s (hs pk)⟩

/-- A cap of n additional passes retains the original law and pays
the one tail allowance for the extractor and its bounded clients. -/
theorem capped (s n : ℕ)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (inj : Function.Injective encode)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    ((fun z => z.1.1) <$> (X).onlineCapped J A q₂ n =ᵈ (X).onlineOriginal J A) ∧
    Pr{let z ← (X).onlineCapped J A q₂ n}[(X).Accepted B z.1.1 ∧ ¬ S.Recovered e encode z.1] ≤
      (4 * q₁ : ℝ≥0∞) / Fintype.card Nonce +
        ((q₂ + 4) * fourEll profile limbs cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card Answer +
        ((X).onlineLimitedScans J A q₂ (n+1) + ((q₂ : ℝ≥0∞) + 5) / ((n+1 : ℕ) : ℝ≥0∞)) ∧
    (∀ z ∈ support ((X).onlineCapped J A q₂ n), z.2 ≤ n+1) := by
  have law := (X).onlineCertifiedCapped J A q₂ s hs n B (fun _ => 1) (S.oneNonce encode inj)
    (S.mult e) (fourSlotBounds profile limbs cfg.reps cfg.bc)
    (S.sound e) q₁
    (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ pk))
    (fun st n => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hq₂ st n))
  refine ⟨law.1,?_,law.2.2⟩
  refine (prEvent_mono _ _ _ (fun z h =>
    ⟨h.1,fun ok => h.2 (S.decoded e encode h.1 ok)⟩)).trans (law.2.1.trans (le_of_eq ?_))
  have num : ((∑ _ : Fin (3+1), (1 : ℕ) : ℕ) : ℝ≥0∞) = 4 := by norm_num
  simp only [num,Nat.cast_one,one_mul,show ((3 : ℕ) : ℝ≥0∞) + 1 = 4 by norm_num,
    mul_comm (q₁ : ℝ≥0∞) 4]
  rw [show (1 : ℝ≥0∞) + (q₂ + 4) = q₂ + 5 by ring]

end DeviceBinding.PSFour.Setup
