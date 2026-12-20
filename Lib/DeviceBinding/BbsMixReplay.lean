-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsMixGame

/-! One final prover run is preserved without filtering. Only its continuation is replayed. -/
namespace DeviceBinding.BbsShows.Mixed
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal BbsVectorPrivacy
open TripleProfile TripleReplay BbsDatePm.Config
open DateComparison.Six (Record Challenge packed packed_injective)
open AnonymousEnrollment MultiUser Pair.Service
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (p : Parameters)
variable (nd : ∀ y, e y p.bp₂ = 0 → y = 0) (A : Adv p)
    {n : ℕ} (a : Schedule (good p) n A.St) (q₂ : ℕ)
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
local notation "K" => p.signingKey (DateComparison.Six.nonce 0)
local notation "Prog" => proceed e C A (good p) a (front p) q₂
local notation "R" => BbsDatePm.Config.relation C e keys id dummy nd
local notation "Binds" => BbsDatePm.Config.binds C e encode
local notation "E" => execute e p a
local notation "Finish" => finish e C A (good p) q₂
local notation "Reporter" => reporter e C A (good p) a (front p) q₂
local notation "request" => auxiliary p.gen p.domain
local notation "Q" => resume e p A a
local notation "T" => retained e p nd A a q₂
local notation "O" => submitted e p nd A a

local notation "Rcv" => Recovered e p nd
local notation "Wins" => Pair.Accepted (Y) Binds
theorem recover (limit : ∀ st j, IsQueryBoundP (A.phase2 st j) (· matches .inr _) q₂) :
    ((fun z => (z.1.1,z.1.2.1)) <$> T =ᵈ O) ∧
    Pr{let z ← T}[Wins z.1.2.1 ∧ ¬ Rcv z.1.2] ≤
      (3 * space p a : ℝ≥0∞) / Fintype.card Challenge +
      ((q₂+3)*BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord +
      (Report.risk (Y) A (Q) q₂ + localLoss (Y) A (Q) q₂) ∧
    expRuns T ≤ (q₂ : ℝ≥0∞) + 4 := by
  refine ⟨to_ordinary (Y) A (Q) q₂ (fun st j => (isQueryBoundP_congr_pred
    fun t => by cases t <;> rfl).mp (limit st j)),?_,
    (Pair.Service.cost (Y) A (Q) q₂ (BbsDatePm.mult V (C).check)).trans (le_of_eq (by push_cast; ring))⟩
  have law := Report.recovery (Y) A (Q) q₂ J R ((C).implements e keys id dummy nd)
    ((C).shape e keys id dummy nd) Binds (fun _ => 1) ((C).oneNonce e encode packed_injective)
    (BbsDatePm.mult V (C).check) (ℓ := BbsDate.ell) (fun _ => ⟨BbsDate.slot_bound,le_rfl⟩)
    ((C).credentialPart e keys id dummy nd) ((C).familyPart e keys id dummy nd)
    ((C).wiringPart e keys id dummy nd) (fun _ _ h => h)
    (fun _ h => (valid e p nd A a _ h).2) (space p a) (fun _ h => (valid e p nd A a _ h).1)
    (fun st j => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (limit st j))
  refine (prEvent_mono _ _ _ (fun z h =>
    ⟨h.1,fun v => h.2 ⟨(C).decoded e keys id dummy nd encode h.1 v.1,v.2⟩⟩)).trans
      (law.trans (le_of_eq ?_))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num [mul_comm (↑(space p a) : ℝ≥0∞)]

end DeviceBinding.BbsShows.Mixed
