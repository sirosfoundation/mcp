-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsShowSwitch

/-! After any entitled prefix, including the empty prefix, a single additional ordinary signing call by the public reduction suffices. The claimant makes no extra call. Fresh and unfiltered recovery use the identical experiment. -/

namespace DeviceBinding.BbsShows
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal BbsVectorPrivacy
open TripleProfile TripleReplay BbsDatePm.Config
open DateComparison.Six (Record)
open Pair.Service
set_option exponentiation.threshold 1024
set_option maxHeartbeats 5800000
set_option maxRecDepth 8192

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (p : Parameters) (M : Record)
    (nd : ∀ y, e y p.bp₂ = 0 → y = 0)
    (A : Adv p) (a : Steps A.St) (notify : A.St → Bool → A.St)
    (q₁ q₂ : ℕ)

local notation "C" => registered p
local notation "keys" => (pure (Parameters.signingKey p (DateComparison.Six.nonce 0)) : ProbComp (ConfiguredBbsSigningKey (BbsDate.Config.setup (BbsDatePm.Config.toConfig C))))
local notation "dummy" => (fun (_ : ConfiguredBbsSigningKey (BbsDate.Config.setup (BbsDatePm.Config.toConfig C))) (_ : Record) =>
    (none : Option (BlsG1 × BLSScalar)))
local notation "V" => BbsDatePm.Config.ports C e
local notation "Stg" => BbsDatePm.setting V (BbsDatePm.Config.check C)
local notation "core" => BbsDatePm.Config.bbs C e keys id dummy nd
local notation "X" => BbsDatePm.socket V (BbsDatePm.Config.check C) (BbsDate.Config.pg (BbsDatePm.Config.toConfig C)) core (BbsDatePm.Config.plugins C e)
local notation "Disc" => (fun z : Submitted => BbsDate.Packet.disclosed (BbsDatePm.Packet.toPacket (Prod.fst z)))
local notation "Y" => Bbs.adapter X (BbsDate.Config.encode (BbsDatePm.Config.toConfig C)) (BbsDate.Config.admits (BbsDatePm.Config.toConfig C)) Disc
local notation "J" => BbsDraw.signer X
local notation "real" => (fun (_ : ConfiguredBbsSigningKey (BbsDate.Config.setup (BbsDatePm.Config.toConfig C))) => enroll e p M a notify)
local notation "front" => (fun i => published p i (M 0) (visibleNym p M))
local notation "Q" => Pair.Service.start (Y) A J real
local notation "R" => BbsDatePm.Config.relation C e keys id dummy nd
local notation "Binds" => BbsDatePm.Config.binds C e encode


local notation "b" => (q₁ + Exposure.reads a + 3*List.length a)

noncomputable def extraBound :=
  (3 * ↑b : ℝ≥0∞) / Fintype.card DateComparison.Six.Challenge +
    ((q₂ + 3) * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord +
    (extraRisk e p M nd A a notify q₂ + (cost a q₁ + 3 / (blsOrder : ℝ≥0∞)) +
      localLoss (Y) A (Q) q₂)

theorem entitledExtra (ready : (DatePm.Ordered.ps p).Ready M)
    (nz : Bm p.gen p.domain M ≠ 0) (s : ℕ)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    Pr{let z ← retained e p M nd A a notify q₂}[(Y).Accepted Binds z.1.2.1 ∧
      ¬ Recovered e p nd z.1.2] ≤ extraBound e p M nd A a notify q₁ q₂ := by
  have law := Report.recovery (Y) A (Q) q₂ J R ((C).implements e keys id dummy nd)
    ((C).shape e keys id dummy nd) Binds (fun _ => 1) ((C).oneNonce e encode
      DateComparison.Six.packed_injective)
    (BbsDatePm.mult V (C).check) (ℓ := BbsDate.ell) (fun _ => ⟨BbsDate.slot_bound,le_rfl⟩)
    ((C).credentialPart e keys id dummy nd) ((C).familyPart e keys id dummy nd)
    ((C).wiringPart e keys id dummy nd) (fun _ _ h => h)
    (fun _ hz => issued (Y) A J real hz) b
    (fun _ hz => final_size (Y) A J real s hs q₁
      (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp
        (hq₁ pk)) b (fun _ st t sz _ hr => (size e p M a notify st t ready nz q₁ sz hr).2.1) hz)
    (fun st n => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hq₂ st n))
  have priced := switch e p M nd A a notify q₁ q₂ ready nz s hs
    (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp
      (hq₁ pk))
  rw [show cost a q₁ + 2 / (blsOrder : ℝ≥0∞) + (blsOrder : ℝ≥0∞)⁻¹ =
    cost a q₁ + 3 / (blsOrder : ℝ≥0∞) by simp only [div_eq_mul_inv]; ring] at priced
  refine (prEvent_mono _ _ _ (fun z h =>
    ⟨h.1,fun v => h.2 ⟨(C).decoded e keys id dummy nd encode h.1 v.1,v.2⟩⟩)).trans
    (law.trans ((add_le_add le_rfl (add_le_add priced le_rfl)).trans (le_of_eq ?_)))
  unfold extraBound
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  rw [mul_comm _ (3 : ℝ≥0∞)]

theorem afterShowsExtra (ready : (DatePm.Ordered.ps p).Ready M)
    (nz : Bm p.gen p.domain M ≠ 0) (s : ℕ)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    ((fun z => (z.1.1,z.1.2.1)) <$> retained e p M nd A a notify q₂ =ᵈ
      original e p M nd A a notify) ∧
    Pr{let z ← retained e p M nd A a notify q₂}[(Y).Accepted Binds z.1.2.1 ∧
      ¬ Recovered e p nd z.1.2] ≤ extraBound e p M nd A a notify q₁ q₂ ∧
    Pr{let z ← retained e p M nd A a notify q₂}[Fresh p z.1.1 z.1.2.1 ∧
      (Y).Accepted Binds z.1.2.1 ∧ ¬ Recovered e p nd z.1.2] ≤ extraBound e p M nd A a notify q₁ q₂ ∧
    Pr{let z ← original e p M nd A a notify}[Fresh p z.1 z.2 ∧
      (Y).Accepted Binds z.2 ∧ ¬ Explains e p nd z.2] ≤ extraBound e p M nd A a notify q₁ q₂ ∧
    (∀ pk, IsQueryBoundP (extraClient e C A a notify front q₂ pk)
      (fun q => q.isRight = true) (s+1)) ∧
    expRuns (retained e p M nd A a notify q₂) ≤ (q₂ : ℝ≥0∞) + 4 := by
  have law : (fun z => (z.1.1,z.1.2.1)) <$> retained e p M nd A a notify q₂ =ᵈ
      original e p M nd A a notify := to_ordinary (Y) A (Q) q₂ (fun st n => (isQueryBoundP_congr_pred
    fun t => by cases t <;> rfl).mp (hq₂ st n))
  have miss := entitledExtra e p M nd A a notify q₁ q₂ ready nz s hs
    (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ pk))
    (fun st n => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hq₂ st n))
  refine ⟨law,miss,(prEvent_mono _ _ _ (fun _ z => z.2)).trans miss,?_,
    extra_calls e p M nd A a notify q₂ s hs,
    (Pair.Service.cost (Y) A (Q) q₂ (BbsDatePm.mult V (C).check)).trans
      (le_of_eq (by push_cast; ring))⟩
  rw [← law.prEvent_eq,prEvent_map]
  refine (prEvent_mono _ _ _ ?_).trans miss
  exact fun _ h => ⟨h.2.1,fun v => h.2.2 (explains e p nd v)⟩

end DeviceBinding.BbsShows
