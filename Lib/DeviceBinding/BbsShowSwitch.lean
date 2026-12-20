-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsShowClients
import Socket.Credential.AdditionalSignature

/-! Even an empty ordinary prefix is covered. Only the reduction makes the additional call. Its successful row remains in the challenger's log. -/

namespace DeviceBinding.BbsShows
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal BbsVectorPrivacy
open TripleProfile TripleReplay BbsDatePm.Config
open DateComparison.Six (Record)
open Pair.Service
set_option exponentiation.threshold 1024
set_option maxHeartbeats 5600000
set_option maxRecDepth 8192

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (p : Parameters) (M : Record)
    (nd : ∀ y, e y p.bp₂ = 0 → y = 0)
    (A : Adv p) (a : Steps A.St) (notify : A.St → Bool → A.St)
    (get : A.St → Option Sample) (q₁ q₂ : ℕ)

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
local notation "sim" => (fun (_ : ConfiguredBbsPublicKey (BbsDate.Config.setup (BbsDatePm.Config.toConfig C))) s t =>
    mimic e a notify s t get front)
local notation "payment" => (fun (_ : ConfiguredBbsSigningKey (BbsDate.Config.setup (BbsDatePm.Config.toConfig C))) s (_ : Table) =>
    fee a s get p.x q₁)
local notation "Q" => Pair.Service.start (Y) A J real
local notation "R" => BbsDatePm.Config.relation C e keys id dummy nd
local notation "Binds" => BbsDatePm.Config.binds C e encode

local notation "new" => (fun (_ : ConfiguredBbsPublicKey
  (BbsDate.Config.setup (BbsDatePm.Config.toConfig C))) => added e C A a notify front)
local notation "request" => auxiliary p.gen p.domain


theorem fixed {z} (hz : z ∈ support ((Y).onlineStart J A)) :
    z.1 = p.signingKey (DateComparison.Six.nonce 0) := by
  unfold Pair.onlineStart at hz
  erw [mem_support_bind_iff] at hz
  obtain ⟨k,hk,hz⟩ := hz
  change k ∈ support keys at hk
  erw [support_pure,Set.mem_singleton_iff] at hk
  erw [mem_support_bind_iff] at hz
  obtain ⟨⟨st,t,log⟩,_,hz⟩ := hz
  erw [support_pure,Set.mem_singleton_iff] at hz
  rw [hz]
  exact hk

noncomputable def extraRisk :=
  Pr{let z ← Pair.onlineTrial J (extraClient e C A a notify front q₂)}[Report.event (Y) z.1 z.2.2 z.2.1]

theorem switch (ready : (DatePm.Ordered.ps p).Ready M)
    (nz : Bm p.gen p.domain M ≠ 0) (s : ℕ)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁) :
    Report.risk (Y) A (Q) q₂ ≤ extraRisk e p M nd A a notify q₂ +
      (cost a q₁ + 2 / (blsOrder : ℝ≥0∞) + (blsOrder : ℝ≥0∞)⁻¹) := by
  unfold extraRisk
  rw [← extra_public e p M nd A a notify q₂]
  refine Supplement.signature (Y) A J real request new q₂ s hs q₁
    (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp
      (hq₁ pk)) (cost a q₁) _ _ ?_ ?_ (atom _ _)
  · intro z hz sz m hm d _ ok
    have fx := fixed e p nd A hz
    rw [fx] at ok ⊢
    change AnonymousEnrollment.checkedBbsSign p.gen p.domain p.x d m ≠ none at ok
    obtain ⟨⟨v,b⟩,hr⟩ := Option.ne_none_iff_exists'.mp ok
    have good : SigEq p.gen p.domain p.x m v b := by
      classical
      have accept := hr
      unfold AnonymousEnrollment.checkedBbsSign at accept
      dsimp only at accept
      split at accept
      · contradiction
      next h =>
        cases accept
        exact (AnonymousEnrollment.checkedBbsSign_success p.gen p.domain p.x d m p.x_ne
          (fun eq => h (.inr (.inl eq))) (fun eq => h (.inr (.inr (.inl eq))))
          (supplied p hm).2.1).2
    obtain ⟨aux,save,valid⟩ := sample_of_success _ _ _ _ _ _ good
    change Session.tv _ (mimic e a notify z.2.1 z.2.2.1
      (fun _ => fromReply p.gen p.domain m
        (AnonymousEnrollment.checkedBbsSign p.gen p.domain p.x d m)) front) ≤ _
    rw [mimic,hr,save]
    exact comparison e p M a notify _ _ ready nz aux valid q₁ sz
  · intro z hz m hm
    rw [fixed e p nd A hz]
    exact (supplied p hm).2.2.le

include nd in
theorem extra_calls (s : ℕ)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (pk : ConfiguredBbsPublicKey (C).setup) :
    IsQueryBoundP (extraClient e C A a notify front q₂ pk)
      (fun q => q.isRight = true) (s+1) :=
  Supplement.send_calls (Y) A request new q₂ s hs pk

end DeviceBinding.BbsShows
