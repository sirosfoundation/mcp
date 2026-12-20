-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSMultiDraw
import DeviceBinding.PSMultiWorld
import DeviceBinding.PSMultiPublic

/-! Compare the ordinary external issuer to the full interleaved prefix separately at every issuer key. No honest-only request is sent. -/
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
theorem conditional (k : Key) :
    Session.tv ((simulateQ ((J).online k) (attack (K k))).run [])
      (execute e base p A a k >>= fun z =>
        (fun x => (x,MultiUser.entitled z.2)) <$> finish e A q₂ P R z.1) ≤
          (W k).exposure (G k) := by
  have split : ∀ m : Record, (P).admits m ∧ (P).Ready m →
      MultiUser.Tree.reply J k m =ᵈ MultiUser.Tree.mixture (draw e base p k) grant m := by
    intro m _
    simp only [MultiUser.Tree.mixture,grant,pure_bind,ite_true]
    rw [draw_law e base p k m]
  have no : ∀ m : Record, (P).admits m ∧ (P).Ready m →
      Pr{let b ← grant m}[b = false] ≤ (0 : ℝ≥0∞) := by simp [grant]
  let f := fun (z : (port GT P).End A.St) (l : List Record) =>
    (fun x => (x,l)) <$> finish e A q₂ P R z
  have h := (W k).publicComparison (G k) 0 empty (draw e base p k) grant 0 split no f
  rw [mul_zero,zero_add] at h
  have law := MultiUser.Tree.projection J k grant
    (simulate e base (published p) (visibleNym p) (K k)) (finish e A q₂ P R) (a.script (K k)) []
  exact le_trans (le_of_eq (congrArg (fun x => Session.tv x
    (execute e base p A a k >>= fun z => f z.1 (MultiUser.entitled z.2))) law)) h

end DeviceBinding.HonestShows.Multi
