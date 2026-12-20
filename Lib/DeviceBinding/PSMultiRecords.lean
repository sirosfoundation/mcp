-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSMultiWorld

/-! The actual entitled rows are justified by prior successful signatures, in the same run as the retained private journal. -/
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
variable (gen : Function.Surjective fun a : BLSScalar => a • base.val)
local notation "W" => world e base p gen
local notation "G" => (fun k => a.game (K k))
local notation "Q" => Multi.start e base p A a
local notation "attack" => (fun pk => issuerClient e base A q₂ P R (published p) (visibleNym p) pk a)

include gen in
omit [SampleableType N] in
theorem records :
    ∀ z ∈ support (Q), CacheSize z.2.2.2.1 (a.cap.reads + 3*a.cap.shows) ∧
      z.2.2.2.2 = MultiUser.entitled z.2.1.2 ∧
      MultiUser.Proven (MultiUser.Tree.reply J z.1) z.2.1.2 ∧
      ∀ m ∈ z.2.2.2.2, Pair.ReplayRecord.Issued U J z.1 m := by
  intro z hz
  change z ∈ support (Multi.start e base p A a) at hz
  unfold Multi.start at hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨k,_,hz⟩ := hz
  rw [support_map] at hz
  obtain ⟨w,hw,rfl⟩ := hz
  have H := ((W k).resources (G k) 0 empty).2 w hw
  refine ⟨H.1.mono (by simp [Port.World.peak,Schedule.game,world]),rfl,H.2.1,?_⟩
  intro m hm
  obtain ⟨ok,r,hr⟩ := H.2.2 m hm
  change some r ∈ support ((fun u => (J).returns k u m) <$> (J).draw k) at hr
  rw [support_map] at hr
  obtain ⟨u,hu,eq⟩ := hr
  exact ⟨ok,u,hu,r,eq⟩

end DeviceBinding.HonestShows.Multi
