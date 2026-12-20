-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsMixLedger
import DeviceBinding.BbsMixTerms

/-! Interleaved BBS at the six-coordinate installation. The joint miss bound and both original-game corollaries are unconditional. -/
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

local notation "Cost" => bound e p nd A a q₂
theorem afterInterleaved
    (limit : ∀ st j, IsQueryBoundP (A.phase2 st j) (· matches .inr _) q₂) :
    ((fun z => (z.1.1,z.1.2.1)) <$> T =ᵈ O) ∧
    (∀ z ∈ support O, z.2.2.1 = MultiUser.entitled z.1.2 ∧
      MultiUser.Proven (sign p) z.1.2 ∧
      ∀ m ∈ z.2.2.1, Pair.ReplayRecord.Issued (Y) J z.2.1 m) ∧
    Pr{let z ← T}[Wins z.1.2.1 ∧ ¬ Rcv z.1.2] ≤ Cost ∧
    Pr{let z ← O}[Wins z.2 ∧ ¬ explained e p nd z.2] ≤ Cost ∧
    Pr{let z ← O}[fresh p z.1 z.2 ∧ Wins z.2 ∧ ¬ explained e p nd z.2] ≤ Cost ∧
    (∀ pk, IsQueryBoundP (Reporter pk) (fun u => u.isRight = true)
      (a.cap.issues + a.cap.corruptions + 1)) ∧
    before e p a ≤ maximum p a ∧
    expRuns T ≤ (q₂ : ℝ≥0∞) + 4 ∧
    (∀ (st : A.St) (t : Table), expRuns (BbsShows.read e C A q₂ (st,t)) ≤ (q₂ : ℝ≥0∞) + 4) := by
  obtain ⟨law,miss,cost⟩ := recover e p nd A a q₂ limit
  have H := transfer e p nd A a q₂
  rw [risk_eq e p nd A a q₂,reports_eq e p nd A a q₂] at miss
  have M : Pr{let z ← T}[Wins z.1.2.1 ∧ ¬ Rcv z.1.2] ≤ Cost :=
    miss.trans (add_le_add le_rfl (add_le_add H le_rfl))
  have U := (unsupported e p nd A a q₂ limit).trans M
  refine ⟨law,fun _ hz => separate e p nd A a hz,M,U,?_,
    calls e C A (good p) a (front p) q₂,(resources e p a).1,cost,terminal e p A q₂⟩
  exact (prEvent_mono _ _ _ (fun _ h => h.2)).trans U

end DeviceBinding.BbsShows.Mixed
