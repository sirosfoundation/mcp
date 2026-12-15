-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnWords

/-! # Reorder three padded independent challenge draws before the final read -/

namespace DeviceBinding.PSFour.Typed.Six

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 540000
set_option maxRecDepth 8192

open G1 G2 SharedBitFSPrivacy SharedBitWirePrivacy OracleComp OracleSpec ENNReal
variable (p : Provision) (d : {s : P256Scalar // s ≠ 0})
    (n : PluginNonce) (r : Fin 6 → BLSScalar)
local notation "pts" => PS.commitments p.pg id (messages d) r
local notation "C" => localDevice (cfg := cfg) request domain pts p.pg 128 32 p.digest n
local notation "W" => deviceWitness (cfg := cfg) request domain p.pg 128 32 p.digest n (messages d) r d

open Star
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) [DecidableEq (PSFour.Address GT 6 6 0)]
local notation "A" => MixedChallenge Profile.sharedBit 4 cfg.reps cfg.bc
local notation "H" => PSFour.Address GT 6 6 0
local notation "S" => registered p
variable (after : PSDate.Holder 6 RawIssuerMessage → PluginNonce →
    OracleComp (ProverSpec (PSFour.Address GT 6 6 0)
      (MixedChallenge .sharedBit 4 cfg.reps cfg.bc)) (Setup.Packet (registered p)))
local notation "runPrefix" => HolderPorts.issuancePrefix S (rawMessages d) after e base

/-- Draw the visible scalar words first, retaining all three independent
challenge decorations for the final public cache. -/
theorem late_padding {F D Y : Type} [SampleableType F] [SampleableType D]
    (k : F → F → F → D → D → D → ProbComp Y) :
    (do let x ← $ᵗ (F × D)
        let y ← $ᵗ (F × D)
        let z ← $ᵗ (F × D)
        k x.1 y.1 z.1 x.2 y.2 z.2) =ᵈ (do
      let a ← $ᵗ F
      let b ← $ᵗ F
      let c ← $ᵗ F
      let u ← $ᵗ D
      let v ← $ᵗ D
      let w ← $ᵗ D
      k a b c u v w) := by
  simp only [SampleableType.uniformSample_prod_eq_bind F D,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right _ fun a => ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun b => ?_
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_bind_swap _ _ _).symm
  refine EvalDistEq.bind_right _ fun u => ?_
  exact EvalDistEq.bind_bind_swap _ _ _

end DeviceBinding.PSFour.Typed.Six
