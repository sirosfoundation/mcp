-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsFamilyRecovery
import Socket.Credential.ServiceReportBound

/-! Entitled history only. The two issuer-side exceptional reports and the candidate are scored by one public client. -/

namespace DeviceBinding.BbsDatePm.Config
open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192

variable {L N k : ℕ} {Msg : Type} (C : Config L N k Msg)
  {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (pair : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  {K : Type} (sample : ProbComp K) (key : K → ConfiguredBbsSigningKey C.setup)
  (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
  (nd : ∀ a, pair a C.setup.bp2 = 0 → a = 0)

local notation "Output" => Packet L N k Msg
local notation "I" => C.setup.issuerModel sample key sign
local notation "V" => C.ports pair
local notation "S" => setting V C.check

local notation "B" => C.bbs pair sample key sign nd
local notation "X" => socket V C.check C.pg B (C.plugins pair)
local notation "Disc" => (fun z : Decorated Output => BbsDate.Packet.disclosed (Packet.toPacket (Prod.fst z)))
local notation "Y" => Bbs.adapter X C.encode C.admits Disc


variable {Nonce Audit : Type} [Fintype Nonce] [SampleableType Nonce] [Inhabited Msg]
  (encode : Nonce → Octets)
  (A : UnfAdv Addresses FieldWord BLSScalar BlsG1 Msg Nonce (Decorated (Packet L N k Msg))
    (ConfiguredBbsPublicKey C.setup) L) (q₁ q₂ : ℕ)

local notation "R" => C.relation pair sample key sign nd
local notation "Binds" => C.binds pair encode
local notation "J" => BbsDraw.signer X


open Pair.Service
variable (real : K → A.St → Cache Addresses FieldWord →
    ProbComp (Audit × A.St × Cache Addresses FieldWord))
    (ideal : ConfiguredBbsPublicKey C.setup → A.St → Cache Addresses FieldWord →
      ProbComp (A.St × Cache Addresses FieldWord))
    (fee : K → A.St → Cache Addresses FieldWord → ℝ≥0∞)
local notation "Q" => Pair.Service.start (Y) A J real
local notation "T" => Pair.Service.keep (Y) A (Q) q₂
local notation "O" => Pair.Service.ordinary A (Q) (S)
local notation "sendR" => Pair.Service.Report.send (Y) A ideal q₂

noncomputable def afterCost (b : ℕ) : ℝ≥0∞ :=
  (3 * b : ℝ≥0∞) / Fintype.card Nonce +
    ((q₂ + 3) * ell : ℝ≥0∞) / Fintype.card FieldWord +
    (Report.issuerRisk (Y) A J ideal q₂ +
      Session.average ((Y).onlineStart J A) (fun z => fee z.1 z.2.1 z.2.2.1) +
      localLoss (Y) A (Q) q₂)

theorem afterExposure (s : ℕ)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (inj : Function.Injective encode)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂)
    (injective : Function.Injective C.encode)
    (b : ℕ) (limit : ∀ k st t, CacheSize t q₁ → ∀ r ∈ support (real k st t), CacheSize r.2.2 b)
    (compare : ∀ z ∈ support ((Y).onlineStart J A), CacheSize z.2.2.1 q₁ →
      Session.tv (Prod.snd <$> real z.1 z.2.1 z.2.2.1)
        (ideal ((Bbs.scheme (X)).pk z.1) z.2.1 z.2.2.1) ≤ fee z.1 z.2.1 z.2.2.1) :
    ((fun z => (z.1.1,z.1.2.1)) <$> T =ᵈ O) ∧
    Pr{let z ← T}[(Y).Accepted Binds z.1.2.1 ∧
      ¬ (C.Recovered pair sample key sign nd encode z.1.2 ∧
        Pair.ReplayRecord.Recovered (Y) J (R) z.1.2)] ≤
        C.afterCost pair sample key sign nd A q₂ real ideal fee b ∧
    (∀ pk, IsQueryBoundP (sendR pk) (fun q => q.isRight = true) s) ∧
    expRuns T ≤ (q₂ : ℝ≥0∞) + 4 := by
  refine ⟨to_ordinary (Y) A (Q) q₂ (fun st n => (isQueryBoundP_congr_pred
    fun t => by cases t <;> rfl).mp (hq₂ st n)),?_,Report.send_calls (Y) A ideal q₂ s hs,
      (Pair.Service.cost (Y) A (Q) q₂ (mult V C.check)).trans (le_of_eq (by push_cast; ring))⟩
  have law := Report.attribution (Y) A J real ideal q₂ R (C.implements pair sample key sign nd)
    (C.shape pair sample key sign nd) Binds (fun _ => 1) (C.oneNonce pair encode inj)
    (mult V C.check) (ℓ := ell) (fun _ => ⟨slot_bound,le_rfl⟩)
    (C.credentialPart pair sample key sign nd) (C.familyPart pair sample key sign nd)
    (C.wiringPart pair sample key sign nd) injective s hs q₁
    (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ pk))
    b (fun _ hz => Pair.Service.final_size (Y) A J real s hs q₁
      (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp
        (hq₁ pk)) b limit hz)
    (fun st n => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hq₂ st n)) fee compare
  refine (prEvent_mono _ _ _ (fun z h =>
    ⟨h.1,fun v => h.2 ⟨C.decoded pair sample key sign nd encode h.1 v.1,v.2⟩⟩)).trans
      (law.trans (le_of_eq ?_))
  unfold afterCost
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num [mul_comm (↑b : ℝ≥0∞)]

end DeviceBinding.BbsDatePm.Config
