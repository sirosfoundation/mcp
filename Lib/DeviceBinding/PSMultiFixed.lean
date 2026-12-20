-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSMultiLive
import DeviceBinding.PSMultiPublic

/-! No replacement of a conditional stored-credential distribution. The bound holds at each actual supported signature and table individually. -/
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
variable (gen : Function.Surjective fun a : BLSScalar => a • base.val)

include gen in
theorem fixed (k : Key) (m : Record) (hm : (DatePm.Ordered.ps p).Ready m)
    (i : Nonce) (t : PTable GT) (b : ℕ) (ht : CacheSize t b)
    (r : Option (PS.Signature BlsG1)) (hr : r ∈ support (MultiUser.Tree.reply J k m)) (_ : r ≠ none) :
    Session.tv (simulate e base (published p) (visibleNym p) (PS.publicKey p.bp₂ k) m (i,t))
      (display e p (PS.publicKey p.bp₂ k) m r (i,t)) ≤ price p (PS.publicKey p.bp₂ k) i t ∧
    ∀ y ∈ support (display e p (PS.publicKey p.bp₂ k) m r (i,t)), CacheSize y.2 (b+3) := by
  change r ∈ support ((fun u => (J).returns k u m) <$> (J).draw k) at hr
  rw [support_map] at hr
  obtain ⟨u,_,rfl⟩ := hr
  let w := (config p).issuedHolder base m k u
  let : MeasurableSpace (Snapshot GT) := ⊤
  refine ⟨(measureETVDist_comm _ _).trans_le
    (HonestShowGate.single e base p m k i t hm gen b ht u), ?_⟩
  have ok : (right p w.key).Valid e w := (fresh p m e base k u hm).2.2.1
  exact fun _ hy => (Held.state e p i t w ok hy).2.2.2 b ht

end DeviceBinding.HonestShows.Multi
