-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourEndpoint

/-! # Four typed PS slots under an explicit issuer law

The raw packet is checked on the actual four responses, including on
rejection. Parameterizing the challenger lets the registration use the
same sampled public key as the signer. Each call still draws a fresh
nonzero multiplier. No signing state is provided to the public client. -/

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

variable (keysLaw : ProbComp (PS.Secret BLSScalar L)) (base : {b : BlsG1 // b ≠ 0}) {Nonce : Type} (encode : Nonce → Octets)
local notation "X" => S.pair (profile := profile) e
local notation "B" => (S.binds encode)
noncomputable def issuerFrom : FreshSigner (PS.scheme e S.C.base L) BlsG1 BlsG1 BLSScalarˣ :=
  {S.C.toConfig.signer e base with keyGen := keysLaw}

local notation "J" => (S.issuerFrom e keysLaw base)

section

variable [DecidableEq (Address GT L N D)] [Fintype Nonce] [SampleableType Nonce]
  [DecidableEq Tom] [Inhabited Msg] [DecidableEq Msg]
  (A : UnfAdv (Address GT L N D) (MixedChallenge profile limbs cfg.reps cfg.bc) BlsG1 BlsG1 Msg Nonce
    (S.Output (profile := profile)) (PS.Public BlsG2 L) L)
  (q₁ q₂ : ℕ)

private theorem decoratedFrom (s : ℕ)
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

end

variable [DecidableEq (Address GT L N D)] [SampleableType Nonce]
  (A : UnfAdv (Address GT L N D) (MixedChallenge profile limbs cfg.reps cfg.bc)
    BlsG1 BlsG1 Msg Nonce S.Packet (PS.Public BlsG2 L) L)
local notation "AD" => Decoration.client (S.keys e) A
local notation "Raw" => Decoration.play (S.pair (profile := profile) e)
  J (S.keys e) A

private theorem dropAnswers {Y U W : Type} (c : ProbComp Y) (raw : ProbComp U)
    (f : Y → W) (dup : U → W) (drop : W → U)
    (inv : ∀ a, drop (dup a) = a) (h : f <$> c =ᵈ dup <$> raw) :
    (fun z => drop (f z)) <$> c =ᵈ raw ∧
      ∀ z ∈ support c, f z = dup (drop (f z)) := by
  constructor
  · have H := EvalDistEq.map h drop
    simp only [Functor.map_map, inv, id_map'] at H
    exact H
  · intro z hz
    have H : f z ∈ support (f <$> c) := by rw [support_map]; exact ⟨z,hz,rfl⟩
    rw [support_eq_of_evalDistEq h,support_map] at H
    obtain ⟨a,_,E⟩ := H
    rw [← E,inv]

private theorem carryFrom {Y : Type} (c : ProbComp Y)
    (f : Y → S.Trace (profile := profile) Nonce)
    (h : f <$> c =ᵈ (X).onlineOriginal J AD) :
    (fun z => S.forget (f z)) <$> c =ᵈ Raw ∧
    ∀ z ∈ support c, (X).Accepted B (f z) ↔ S.AcceptsPacket e encode (S.forget (f z)) := by
  have exactLaw : (X).onlineOriginal J AD = (S.duplicate <$> Raw) :=
    Decoration.original_law (X) J (S.keys e) A (S.hash_read e)
  rw [exactLaw] at h
  obtain ⟨marg,diag⟩ := dropAnswers c Raw f S.duplicate S.forget (fun _ => rfl) h
  refine ⟨marg,?_⟩
  intro z hz
  exact (diag z hz).symm ▸ S.accepted_iff e encode (S.forget (f z))

variable [Fintype Nonce] [DecidableEq Tom] [Inhabited Msg] [DecidableEq Msg]
    (q₁ q₂ s : ℕ)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (inj : Function.Injective encode)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂)

include hs inj hq₁ hq₂

/-- The original game keeps its complete law, including rejections. The
four extra reads belong to the derived client and its reductions. -/
theorem originalFrom :
    ((fun z => S.forget z.1.1) <$> (X).onlineRetained J AD (q₂+4) =ᵈ Raw) ∧
    Pr{let z ← (X).onlineRetained J AD (q₂+4)}[
      S.AcceptsPacket e encode (S.forget z.1.1) ∧ ¬ S.Recovered e encode z.1] ≤
      (4 * q₁ : ℝ≥0∞) / Fintype.card Nonce +
        ((q₂ + 8) * fourEll profile limbs cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card Answer +
        (X).onlineScans J AD (q₂+4) ∧
    expRuns ((X).onlineRetained J AD (q₂+4)) ≤ (q₂ : ℝ≥0∞) + 9 := by
  obtain ⟨eq,fail,cost⟩ := S.decoratedFrom e keysLaw base encode AD q₁ (q₂+4) s hs inj
    (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ pk))
    (fun st n => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp
      (Decoration.calls (S.keys e) A q₂
        (fun u v => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hq₂ u v)) st n))
  obtain ⟨raw,agree⟩ := S.carryFrom e keysLaw base encode A
    ((X).onlineRetained J AD (q₂+4)) (fun z => z.1.1) eq
  refine ⟨raw,?_,cost.trans (le_of_eq ?_)⟩
  · refine (prEvent_mono_of_support _ _ _ ?_).trans (fail.trans (le_of_eq ?_))
    · exact fun z hz h => ⟨(agree z hz).mpr h.1,h.2⟩
    · rw [show (↑(q₂+4 : ℕ) + 4 : ℝ≥0∞) = q₂ + 8 by push_cast; ring]
      rfl
  · push_cast
    ring

end DeviceBinding.PSFour.Setup
