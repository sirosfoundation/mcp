-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSMultiOriginal
import DeviceBinding.PSMultiRecords

/-! The private successful journal and charged rows survive projection to the original experiment. Honest reservations appear only in the former until the first release. -/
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
theorem snapshot {z} (hz : z ∈ support (Q)) :
    z.2.2.2.2 = MultiUser.entitled z.2.1.2 ∧
    MultiUser.Proven (MultiUser.Tree.reply J z.1) z.2.1.2 :=
  ⟨(records e base p A a gen z hz).2.1,(records e base p A a gen z hz).2.2.1⟩

include gen in
theorem separate {z} (hz : z ∈ support (original e base p A a)) :
    z.2.2.1 = MultiUser.entitled z.1.2 ∧
    MultiUser.Proven (MultiUser.Tree.reply J z.2.1) z.1.2 ∧
    ∀ m ∈ z.2.2.1, Pair.ReplayRecord.Issued U J z.2.1 m := by
  unfold original Pair.Service.ordinary at hz
  erw [mem_support_bind_iff] at hz
  obtain ⟨w,hw,hz⟩ := hz
  have H := (records e base p A a gen w hw).2
  erw [mem_support_bind_iff] at hz
  obtain ⟨j,_,hz⟩ := hz
  erw [support_map] at hz
  obtain ⟨_,_,rfl⟩ := hz
  exact H

end DeviceBinding.HonestShows.Multi
