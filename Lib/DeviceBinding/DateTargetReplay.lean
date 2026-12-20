-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.DateTargetLaw

/-! # Lift a conditional comparison to the actual issuing and replaying client

The conditional estimate concerns the pre-verifier attempt at each key,
signing tape and nonce. All of these draws keep their original law. -/

namespace DeviceBinding.DateComparison.Six.Transfer

open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open ENNReal
variable (p : Parameters) (M : Record) (draw : ProbComp Nonce)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    [DecidableEq (PSDate.Address GT 6 2 1)]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) (τ : PTable GT)


theorem observe (ε : ℝ≥0∞)
    (bound : ∀ (k : PS.Secret BLSScalar 6) (u : BLSScalarˣ) (i : Nonce),
      let C := pp p (PS.publicKey p.bp₂ k)
      let w := C.issuedHolder base M k u
      Session.tv (C.rebuilt e p.cyclic w (pluginNonce i) (recipePs p.digest) τ)
        (C.rebuildSim e p.cyclic (pluginNonce i) (recipePs p.digest)
          base.val τ w.key (w.record ∘ C.rev)) ≤ ε) :
    Session.tv (pView p M draw e base τ) (pSim draw e base τ (pPublic p) (M 0)) ≤ ε := by
  let sim := pContinuation draw e base τ (pPublic p) (M 0)
  let : MeasurableSpace (PVisible GT) := ⊤
  have move (k : PS.Secret BLSScalar 6) :
      ((pp p (PS.publicKey p.bp₂ k)).signer e base).draw k >>= (fun _ =>
        sim (PS.publicKey p.bp₂ k)) =ᵈ sim (PS.publicKey p.bp₂ k) :=
    EvalDistEq.bind_const _ _
  have law := EvalDistEq.bind_right ($ᵗ PS.Secret BLSScalar 6) move
  unfold pSim PSDate.Config.publicKeys
  rw [bind_map_left,Session.tv]
  refine le_trans (le_of_eq (measureETVDist_congr EvalDistEq.rfl law.symm)) ?_
  simp only [pView,signPs,map_bind,map_pure]
  refine mix_cost _ _ _ _ fun k => ?_
  refine mix_cost _ _ _ _ fun u => ?_
  unfold sim pContinuation
  refine mix_cost _ _ _ _ fun i => ?_
  let pk := PS.publicKey p.bp₂ k
  let C := pp p pk
  let w := C.issuedHolder base M k u
  have h := bound k u i
  let real := C.rebuilt e p.cyclic w (pluginNonce i) (recipePs p.digest) τ
  let ideal := C.rebuildSim e p.cyclic (pluginNonce i) (recipePs p.digest)
    base.val τ w.key (w.record ∘ C.rev)
  let save := fun (z : Report (PSDate.Address GT 6 2 1) (PSDate.Packet 6 2 1 BLSScalar)) =>
    (pk,i,z)
  change Session.tv (recorded (C.setting e) (packetOf <$> real) >>= pure ∘ save)
    (save <$> recorded (C.setting e) (packetOf <$> ideal)) ≤ _
  rw [← map_eq_bind_pure_comp]
  exact (keep_cost _ _ save).trans
    ((replay_cost (C.setting e) _ _).trans ((keep_cost real ideal packetOf).trans h))

end DeviceBinding.DateComparison.Six.Transfer
