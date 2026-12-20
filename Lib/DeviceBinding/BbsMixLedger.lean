-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsMixReplay

/-! The same successful row is used at every signed position. Freshness tests every attempted display nonce and ignores answer decorations when checking for a copied packet. -/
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

def explained (z : Original p) :=
  ∃ u m, Pair.ReplayRecord.Explains (Y) J R z u m

def fresh (log : Audit n) (z : Original p) :=
  ∀ row ∈ log.1, DateComparison.Six.nonce z.2.2.1 ≠ row.1 ∧
    ∀ y, row.2.2 = some y → ∀ w, y.1 = some w → ∀ o, w.1.1 = some o → z.2.2.2.1.1 ≠ o.1

theorem separate {z} (hz : z ∈ support O) :
    z.2.2.1 = MultiUser.entitled z.1.2 ∧ MultiUser.Proven (sign p) z.1.2 ∧
    ∀ m ∈ z.2.2.1, Pair.ReplayRecord.Issued (Y) J z.2.1 m := by
  unfold submitted Pair.Service.ordinary at hz
  erw [mem_support_bind_iff] at hz
  obtain ⟨w,hw,hz⟩ := hz
  have H := (valid e p nd A a w hw).2
  erw [mem_support_bind_iff] at hz
  obtain ⟨j,_,hz⟩ := hz
  erw [support_map] at hz
  obtain ⟨_,_,rfl⟩ := hz
  unfold resume at hw
  erw [support_map] at hw
  obtain ⟨u,hu,rfl⟩ := hw
  exact ⟨rfl,((resources e p a).2 _ hu).2.1,H⟩

theorem unsupported (limit : ∀ st j, IsQueryBoundP (A.phase2 st j) (· matches .inr _) q₂) :
    Pr{let z ← O}[Wins z.2 ∧ ¬ explained e p nd z.2] ≤
      Pr{let z ← T}[Wins z.1.2.1 ∧ ¬ Rcv z.1.2] := by
  rw [← (recover e p nd A a q₂ limit).1.prEvent_eq,prEvent_map]
  refine prEvent_mono _ _ _ ?_
  rintro z ⟨ok,no⟩
  refine ⟨ok,fun good => no ?_⟩
  obtain ⟨_,u,m,_,_,_,_,h,_⟩ := good.2
  exact ⟨u,m,h⟩

end DeviceBinding.BbsShows.Mixed
