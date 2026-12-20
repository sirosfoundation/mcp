-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSMultiPort

/-! Every submitted admitted request gets a fresh supported PS signature. -/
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

noncomputable def draw (k : Key) (m : Record) : ProbComp (PS.Signature BlsG1) :=
  (fun u : BLSScalarˣ => PS.sign k m ((u : BLSScalar) • base.val)) <$> (J).draw k

omit [DecidableEq (Address GT)] in
theorem draw_law (k : Key) (m : Record) :
    MultiUser.Tree.reply J k m = (some <$> draw e base p k m) := by
  unfold draw
  rw [Functor.map_map]
  rfl

omit [DecidableEq (Address GT)] in
theorem signed (k : Key) (m : Record) (s : PS.Signature BlsG1)
    (hs : some s ∈ support (MultiUser.Tree.reply J k m)) :
    PS.verify e (config p).base (PS.publicKey p.bp₂ k) m s := by
  change some s ∈ support ((fun u => (J).returns k u m) <$> (J).draw k) at hs
  rw [support_map] at hs
  obtain ⟨u,_,hu⟩ := hs
  obtain ⟨r,h,v⟩ := (config p).signer_correct e base k u m
  have hr : r = s := Option.some.inj (h.symm.trans hu)
  exact hr ▸ v

end DeviceBinding.HonestShows.Multi
