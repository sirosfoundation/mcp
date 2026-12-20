-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSMultiRecords
import DeviceBinding.PSMultiDraw

/-! Each entitled row has a genuine supported PS signature on the same vector and passes the admission rule. -/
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
theorem ledger :
    ∀ z ∈ support (Q), z.2.2.2.2 = MultiUser.entitled z.2.1.2 ∧
      ∀ m ∈ z.2.2.2.2, (P).admits m ∧
        ∃ s, some s ∈ support (MultiUser.Tree.reply J z.1 m) ∧
          PS.verify e (config p).base (K z.1) m s := by
  intro z hz
  have H := (records e base p A a gen z hz).2
  refine ⟨H.1,?_⟩
  intro m hm
  obtain ⟨ok,u,hu,s,hs⟩ := H.2.2 m hm
  have h : some s ∈ support (MultiUser.Tree.reply J z.1 m) := by
    change some s ∈ support ((fun u => (J).returns z.1 u m) <$> (J).draw z.1)
    rw [support_map]
    exact ⟨u,hu,hs⟩
  exact ⟨ok,s,h,signed e base p z.1 m s h⟩

end DeviceBinding.HonestShows.Multi
