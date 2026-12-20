-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsMixClient
import Socket.Credential.MultiVariableEvent

/-! Condition on the extra successful query. No comparison argument uses its stored issuer state. -/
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

noncomputable def scored := (E) >>= fun z =>
  (fun w => (w,MultiUser.entitled z.2)) <$> Finish z.1
noncomputable def fee := (a.cap.corruptions : ℝ≥0∞) * (2 / blsOrder) + before e p a

noncomputable local instance : Inhabited (BlsG1 × BLSScalar) := ⟨(0,0)⟩
theorem comparison (m : Record) (r : Option Reply) (t : Sample)
    (save : fromReply p.gen p.domain m r = some t) (valid : t.Valid p.x) :
    Session.tv (scored e p A a q₂) (Tree.answer Prog J K m r) ≤ fee e p A a := by
  let : MeasurableSpace (ExtOut Submitted (BbsDatePm.ScalarProofs V) × List Record) := ⊤
  have H := (world e p t valid).publicComparison (game (good p) a) 0
    ⟨[],le_rfl,fun _ h => by contradiction⟩ (fun z => pending (coin p z)) grant
    (2 / blsOrder) (splitLaw p) (refusal p)
    (fun z l => (fun w => (w,l)) <$> Finish z)
  unfold Tree.answer proceed
  change fromReply (C).setup.generators (C).issuer.domain m r = some t at save
  rw [save]
  erw [Tree.projection]
  exact (measureETVDist_comm _ _).trans_le H

end DeviceBinding.BbsShows.Mixed
