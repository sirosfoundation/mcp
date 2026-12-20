-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSMultiConditional
import DeviceBinding.PSMultiScore

/-! Exact erasure of the latent PS signatures once the honest shows have been simulated. This equality alone makes no comparison to a real presentation. -/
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

omit [SampleableType N] in
theorem exact_delay (k : Key) {B : Type} (f : (port GT P).End A.St → List Record → ProbComp B) :
    MultiUser.Tree.delayed (MultiUser.Tree.reply J k) grant
      (simulate e base (published p) (visibleNym p) (K k)) f (a.script (K k)) [] =ᵈ
    MultiUser.Tree.play (MultiUser.Tree.reply J k)
      (fun m _ => simulate e base (published p) (visibleNym p) (K k) m)
      (fun z j => f z (MultiUser.entitled j)) (a.script (K k)) (fun _ => none) [] := by
  have B := Port.checked (a.steps (K k))
    (Port.start (port GT P) n (a.first (K k)) (fun _ => none) a.cap)
  apply Session.eq_of_zero
  have H := MultiUser.Tree.deferred (MultiUser.Tree.reply J k) (draw e base p k) grant
    (simulate e base (published p) (visibleNym p) (K k)) f (P).admits (P).Ready 0
    (fun m _ => by
      simp only [MultiUser.Tree.mixture,grant,pure_bind,ite_true]
      rw [draw_law e base p k m])
    (fun m _ => by rw [draw_law e base p k m,Session.same])
    (a.script (K k)) a.cap.issues a.cap.corruptions B.1 B.2
  rw [mul_zero] at H
  exact H

theorem delayed_trial (k : Key) :
    (simulateQ ((J).online k) (attack (K k))).run [] =ᵈ
      MultiUser.Tree.play (MultiUser.Tree.reply J k)
        (fun m _ => simulate e base (published p) (visibleNym p) (K k) m)
        (fun z j => finalPair e p A q₂ z (MultiUser.entitled j))
        (a.script (K k)) (fun _ => none) [] := by
  have law := MultiUser.Tree.projection J k grant
    (simulate e base (published p) (visibleNym p) (K k)) (finish e A q₂ P R) (a.script (K k)) []
  unfold issuerClient
  erw [law]
  exact exact_delay e base p A a k (finalPair e p A q₂)

end DeviceBinding.HonestShows.Multi
