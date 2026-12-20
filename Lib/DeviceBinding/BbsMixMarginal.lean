-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsMixGame
import DeviceBinding.BbsMixComparison
import Socket.Credential.MultiReport

/-! The marginal includes the whole successful entitled list and every exception scored by the signer game. -/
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

theorem risk_eq : Report.risk (Y) A (Q) q₂ =
    Pr{let w ← scored e p A a q₂}[Report.event (Y) K w.2 w.1] := by
  have H := projectedRisk (Y) A q₂ K E (fun z => (z.1.2.2,z.2))
    (fun z => (z.1.1,z.1.2.1)) (fun z => MultiUser.entitled z.2)
  have enc : ∀ l : List Record, l.map (fun m => (Y).frame.enc ∘ m) = l := by
    intro l
    change l.map id = l
    rw [List.map_id]
  simp only [enc] at H
  exact H

end DeviceBinding.BbsShows.Mixed
