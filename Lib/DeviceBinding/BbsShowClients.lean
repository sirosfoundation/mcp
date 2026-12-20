-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsAfterShows
import DeviceBinding.BbsShowAuxiliary
import Socket.Credential.AdditionalPrefix

/-! Both issuer clients admit definitions using just the public installation, ordinary prover state, observer and visible data. Neither has a parameter for a holder credential, private log or issuing exponent. -/

namespace DeviceBinding.BbsShows
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal BbsVectorPrivacy
open TripleProfile TripleReplay BbsDatePm.Config
open DateComparison.Six (Record)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192

open Pair.Service FirstAccepting Rewinding
open DateComparison.Six (Challenge)
section
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (cfg : BbsDatePm.Config 6 2 2 BLSScalar)
  (A : UnfAdv Addr FieldWord BLSScalar BlsG1 BLSScalar Challenge Submitted
    (ConfiguredBbsPublicKey cfg.setup) 6)
  (a : Steps A.St) (notify : A.St → Bool → A.St)
  (pub : Nonce → Published) (q : ℕ)

local notation "Vo" => BbsDatePm.setting (cfg.ports e) cfg.check
local notation "Spec" => unifSpec + Issuance.Send BLSScalar BlsG1 BLSScalar 6

noncomputable def forward (pk : ConfiguredBbsPublicKey cfg.setup) :
    OracleComp (Spec) (A.St × Table) := do
  let (s,t) ← (simulateQ (Issuance.forward cfg.encode cfg.admits) (A.phase1 pk)).run (fun _ => none)
  liftComp (pure (s,t) : ProbComp _) (Spec)

noncomputable def read (r : A.St × Table) := do
  let n ← $ᵗ Challenge
  FirstAccepting.extract Vo (fun _ => slot1 bbsScalarView BbsDate.ell)
    q (phase2Prover A r.1 r.2 n)

noncomputable def directClient (get : A.St → Option Sample) (pk : ConfiguredBbsPublicKey cfg.setup) :
    OracleComp (Spec) (ExtOut Submitted (BbsDatePm.ScalarProofs (cfg.ports e))) := do
  let (st,t) ← (simulateQ (Issuance.forward cfg.encode cfg.admits) (A.phase1 pk)).run (fun _ => none)
  liftComp (Prod.fst <$> (mimic e a notify st t get pub >>= read e cfg A q)) (Spec)

noncomputable def added (s : A.St) (t : Table) (m : Record) (r : Option (BlsG1 × BLSScalar)) :=
  mimic e a notify s t (fun _ => fromReply cfg.setup.generators cfg.issuer.domain m r) pub

noncomputable def extraClient (pk : ConfiguredBbsPublicKey cfg.setup) :
    OracleComp (Spec) (ExtOut Submitted (BbsDatePm.ScalarProofs (cfg.ports e))) := do
  let z ← forward cfg A pk
  let m ← liftComp (auxiliary cfg.setup.generators cfg.issuer.domain) (Spec)
  let r ← liftM ((Spec).query (.inr m))
  liftComp (Prod.fst <$> (added e cfg A a notify pub z.1 z.2 m r >>= read e cfg A q)) (Spec)

end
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

theorem direct_public :
    Report.send (Y) A sim q₂ = directClient e C A a notify front q₂ get := rfl
theorem extra_public :
    Supplement.send (Y) A request new q₂ = extraClient e C A a notify front q₂ := rfl

end DeviceBinding.BbsShows
