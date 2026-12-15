-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.DateTargetReplay
import DeviceBinding.DateSourceLaw

/-! # One-application privacy transfer from BBS with DATE to PS with DATE

The source is a real BBS attempt starting from empty. Rebuild the PS
credential on its own table and rerun both of its actual verifier reads.
The earlier whole-view bound pays for the shared DATE component. The
auxiliary pair belongs to that earlier comparison alone. -/

namespace DeviceBinding.DateComparison.Six.Transfer

open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192


open ENNReal Session.Replacement
variable (p : Parameters) (M : Record) (draw : ProbComp Nonce)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    [DecidableEq (PSDate.Address GT 6 2 1)]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) (τ : PTable GT)
    (aux : IssuerSample BlsG1)
    (ready : (DatePm.Ordered.ps p).Ready M)
    (gen : Function.Surjective fun r : BLSScalar => r • base.val)
local notation "emptyB" => (fun _ : BbsDate.Addresses => (none : Option FieldWord))

include ready gen in
theorem priced (prior : Finset (PSDate.Address GT 6 2 1)) (cover : PCover p τ prior)
    (ε ρ : ℝ≥0∞)
    (old : ∀ i, Session.tv (bView p M (pure i) e emptyB)
      (bSim (pure i) e emptyB aux (bPublic p (M 0))) ≤ ε)
    (miss : ∀ i, Pr{let z ← bView p M (pure i) e emptyB}[project z = none] ≤ ρ) :
    Session.tv (pView p M draw e base τ) (pSim draw e base τ (pPublic p) (M 0)) ≤
      (prior.card : ℝ≥0∞) / blsOrder + (ε + ρ) := by
  refine observe p M draw e base τ _ fun k u i => ?_
  let pk := PS.publicKey p.bp₂ k
  let : MeasurableSpace (PSDate.Config.Result GT 6 2 1 BLSScalar) := ⊤
  have H := transfer project _ _ (source p M i) (surrogate p i)
    (restore p i e base τ (M 0) pk) _ _
    ε ρ _ 0 (old i) (realProjection p M i e) (modelProjection p M i e aux)
    (miss i) (actual p M i e base τ k u ready gen prior cover)
    (show Session.tv _ ((pp p pk).rebuildSim e p.cyclic (pluginNonce i)
      (recipePs p.digest) base.val τ pk (fun _ => M 0)) ≤ 0 from by
      unfold Session.tv
      rw [measureETVDist_congr (simulated p i e base τ k (M 0)) EvalDistEq.rfl,
        measureETVDist_self])
  rw [add_zero] at H
  exact H

include ready gen in
theorem fromBbs (num : Bm p.gen p.domain M ≠ 0) (valid : aux.Valid p.x)
    (prior : Finset (PSDate.Address GT 6 2 1)) (cover : PCover p τ prior) :
    Session.tv (pView p M draw e base τ) (pSim draw e base τ (pPublic p) (M 0)) ≤
      (prior.card : ℝ≥0∞) / blsOrder + (2 ^ 250 : ℝ≥0∞)⁻¹ := by
  have old (i : Nonce) : Session.tv (bView p M (pure i) e emptyB)
      (bSim (pure i) e emptyB aux (bPublic p (M 0))) ≤ 0 := by
    have H := bPrivate p M (pure i) e emptyB aux ready num valid ∅
      (fun _ _ _ _ h => nomatch h)
    rwa [Finset.card_empty,Nat.cast_zero,ENNReal.zero_div] at H
  simpa only [zero_add] using priced p M draw e base τ aux ready gen prior cover 0
    (2 ^ 250 : ℝ≥0∞)⁻¹ old (fun i => missing p M i e ready num)

include ready gen in
theorem fromBbs_empty (num : Bm p.gen p.domain M ≠ 0) (valid : aux.Valid p.x) :
    Session.tv (pView p M draw e base (fun _ => none))
      (pSim draw e base (fun _ => none) (pPublic p) (M 0)) ≤ (2 ^ 250 : ℝ≥0∞)⁻¹ := by
  have H := fromBbs p M draw e base (fun _ => none) aux ready gen num valid ∅
    (fun _ _ _ _ _ h => nomatch h)
  rwa [Finset.card_empty,Nat.cast_zero,ENNReal.zero_div,zero_add] at H

end DeviceBinding.DateComparison.Six.Transfer
