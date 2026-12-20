-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DatePrivacyTransfer

/-! # DATE transfer for a held PS credential

Fix the actual key, signing draw and nonce before comparing the two kernels.
The cover is for this key and nonce and must work for all new commitments.
An empty BBS cache is used only in the auxiliary comparison. -/

namespace DeviceBinding.DateComparison.Six.Transfer.Held

open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec ENNReal Session.Replacement
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable (p : Parameters) (M : Record) (i : Nonce)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    [DecidableEq (PSDate.Address GT 6 2 1)]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) (τ : PTable GT)
    (k : PS.Secret BLSScalar 6) (u : BLSScalarˣ)
local notation "K" => PS.publicKey p.bp₂ k
local notation "C" => pp p K
local notation "W" => PSDate.Config.issuedHolder C base M k u
local notation "N" => pluginNonce i
local notation "Dg" => recipePs p.digest
local notation "emptyB" => (fun _ : BbsDate.Addresses => (none : Option FieldWord))

def Covers (pk : VectorKey) (prior : Finset (PSDate.Address GT 6 2 1)) : Prop :=
  ∀ a v, (pp p pk).named N a v → (τ a).isSome → a ∈ prior

theorem fixed_wallet (ready : (DatePm.Ordered.ps p).Ready M)
    (num : Bm p.gen p.domain M ≠ 0) (aux : IssuerSample BlsG1) (valid : aux.Valid p.x)
    (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (prior : Finset (PSDate.Address GT 6 2 1)) (h : Covers p i τ K prior) :
    Session.tv ((C).rebuilt e p.cyclic W N Dg τ)
      ((C).rebuildSim e p.cyclic N Dg base.val τ K (fun _ => M 0)) ≤
      (prior.card : ℝ≥0∞) / blsOrder + (2 ^ 250 : ℝ≥0∞)⁻¹ := by
  have old : Session.tv (bView p M (pure i) e emptyB)
      (bSim (pure i) e emptyB aux (bPublic p (M 0))) ≤ 0 := by
    have H := bPrivate p M (pure i) e emptyB aux ready num valid ∅
      (fun _ _ _ _ hx => nomatch hx)
    rwa [Finset.card_empty,Nat.cast_zero,ENNReal.zero_div] at H
  have rebuild : Session.tv ((C).rebuilt e p.cyclic W N Dg τ)
      (source p M i >>= restore p i e base τ (M 0) K) ≤
      (prior.card : ℝ≥0∞) / blsOrder := by
    have ok := (C).issuedValid e base M ready.lo ready.hi k u
    simp only [source,bind_assoc,pure_bind]
    exact (C).current e p.cyclic W N Dg base.val τ gen ok prior h
  let : MeasurableSpace (PSDate.Config.Result GT 6 2 1 BLSScalar) := ⊤
  have H := transfer project _ _ (source p M i) (surrogate p i)
    (restore p i e base τ (M 0) K) _ _
    0 _ _ 0 old (realProjection p M i e) (modelProjection p M i e aux)
    (missing p M i e ready num) rebuild
    (show Session.tv _ ((C).rebuildSim e p.cyclic N Dg base.val τ K (fun _ => M 0)) ≤ 0 from by
      unfold Session.tv
      rw [measureETVDist_congr (simulated p i e base τ k (M 0)) EvalDistEq.rfl,
        measureETVDist_self])
  simpa only [zero_add,add_zero] using H

abbrev Delivery (GT : Type) :=
  Result (PSDate.Address GT 6 2 1) (PSDate.Packet 6 2 1 BLSScalar) × Option Bool

/-- The state carried forward is the verifier's cache. The wallet cache remains visible. -/
def deliver (z : Report (PSDate.Address GT 6 2 1) (PSDate.Packet 6 2 1 BLSScalar)) :
    Delivery GT × PTable GT := ((z.1,z.2.1),z.2.2)

noncomputable def real (w : PSDate.Holder 6 BLSScalar) : ProbComp (Delivery GT × PTable GT) :=
  deliver <$> recorded ((pp p w.key).setting e)
    (packetOf <$> (pp p w.key).rebuilt e p.cyclic w N Dg τ)

noncomputable def ideal (pub : PSetup) (shown : BLSScalar) (pk : VectorKey) :
    ProbComp (Delivery GT × PTable GT) :=
  let X := ByIssuer.install pub.config contextPs pk
  deliver <$> recorded (X.setting e)
    (packetOf <$> X.rebuildSim e pub.cyclic N (recipePs pub.digest) base.val τ pk (fun _ => shown))

theorem fixed_report (ready : (DatePm.Ordered.ps p).Ready M)
    (num : Bm p.gen p.domain M ≠ 0) (aux : IssuerSample BlsG1) (valid : aux.Valid p.x)
    (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (prior : Finset (PSDate.Address GT 6 2 1)) (h : Covers p i τ K prior) :
    Session.tv (real p i e τ W) (ideal i e base τ (pPublic p) (M 0) K) ≤
      (prior.card : ℝ≥0∞) / blsOrder + (2 ^ 250 : ℝ≥0∞)⁻¹ := by
  have H := fixed_wallet p M i e base τ k u ready num aux valid gen prior h
  exact (keep_cost _ _ deliver).trans
    ((replay_cost ((C).setting e) _ _).trans ((keep_cost _ _ packetOf).trans H))

end DeviceBinding.DateComparison.Six.Transfer.Held
