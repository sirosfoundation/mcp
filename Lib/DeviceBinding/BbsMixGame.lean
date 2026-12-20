-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsMixClient
import DeviceBinding.BbsMixSize
import Socket.Credential.MultiProject

/-! Run the final prover on the actual last cache. The ordinary and retaining trials both keep the original journal. -/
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

abbrev Audit (n : ℕ) := (interface (fun _ => True)).Trail × MultiUser.Journal n Record Reply
noncomputable def resume :=
  (fun z => (K,(z.1.2.2,z.2),z.1.1,z.1.2.1,MultiUser.entitled z.2)) <$> E
local notation "Q" => resume e p A a

noncomputable def submitted : ProbComp (Audit n × Original p) :=
  Pair.Service.ordinary (I := Bbs.scheme (X)) A (Q) (Stg)
noncomputable def retained := Pair.Service.keep (Y) A (Q) q₂
theorem valid :
    ∀ z ∈ support (Q), CacheSize z.2.2.2.1 (space p a) ∧
    ∀ m ∈ z.2.2.2.2, Pair.ReplayRecord.Issued (Y) J z.1 m := by
  intro z hz
  rw [resume,support_map] at hz
  obtain ⟨u,hu,rfl⟩ := hz
  have H := (resources e p a).2 u hu
  refine ⟨H.1,fun m hm => ?_⟩
  obtain ⟨adm,r,hr⟩ := H.2.2 m hm
  rw [sign,support_map] at hr
  obtain ⟨d,hd,ok⟩ := hr
  exact ⟨adm,d,hd,r,ok⟩

end DeviceBinding.BbsShows.Mixed
