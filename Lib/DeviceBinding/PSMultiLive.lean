-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSMultiPort

/-! The real execute draws a key once and reserves each slot at most once. The stored credential is used on every display until disclosure. -/
namespace DeviceBinding.HonestShows.Multi
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal
open TripleProfile TripleProfile.Swap
open DateComparison.Six (Record VectorKey config contextPs)
open HonestShowGate
open Socket.Credential.MultiUser
open TripleAttribution.ByIssuer
open Pair.Service

set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {GT N : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) (p : Parameters)
local notation "P" => DatePm.Ordered.ps p
local notation "R" => (fun pk => contextPs pk ++ scope p)
local notation "U" => TripleAttribution.ByIssuer.pair P R e
local notation "V" => TripleAttribution.ByIssuer.setting P R e
local notation "J" => PSDate.Config.signer (config p) e base
local notation "Rel" => PSDatePm.Config.relation P e

variable [DecidableEq (Address GT)] [SampleableType N] {n : ℕ}
    (A : Adv GT N) (q₂ : ℕ)
variable (a : Schedule GT (DatePm.Ordered.ps p) n A.St)
local notation "K" => PS.publicKey p.bp₂

noncomputable def display (p : Parameters) (pk : VectorKey) (m : Record)
    (s : Option (PS.Signature BlsG1)) (q : Nonce × PTable GT) :=
  Held.holder p q.1 e q.2 ⟨pk,m,s.getD (0,0)⟩

abbrev History (GT : Type) [DecidableEq (Address GT)] (C : Installed) (n : ℕ) :=
  (port GT C).Trail × MultiUser.Journal n Record (PS.Signature BlsG1)

noncomputable def execute (k : Key) :=
  MultiUser.Tree.play (MultiUser.Tree.reply J k) (display e p (K k)) MultiUser.Tree.snapshot
    (a.script (K k)) (fun _ => none) []

noncomputable def start :
    ProbComp (Key × History GT P n × A.St × PTable GT × List Record) := do
  let k ← (J).keyGen
  (fun z => (k,(z.1.2.2,z.2),z.1.1,z.1.2.1,MultiUser.entitled z.2)) <$> execute e base p A a k

end DeviceBinding.HonestShows.Multi
