-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnCachePrivacy

/-! # Two arbitrary dummy packets and one actual snapshot experiment -/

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

open Socket.Credential.Session MeasureTheory
variable (direct : Bool)
    (d' : {s : P256Scalar // s ≠ 0})
    (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (dummy dummy' : (registered p).Packet)
    {Ns : Type} (embed : Ns → PluginNonce) [SampleableType Ns]
local notation "coins" => (embed <$> ($ᵗ Ns))
local notation "sim" => sampleRetained p e base coins (simulateCache p e base direct)

/-- The four monitor reads remain in the computation. The cache we
expose is taken before them and includes all real failed wallet attempts.
The dummy packet never becomes a presentation. -/
theorem snapshotSimulation (span : Function.Surjective fun a : BLSScalar => a • base.val) :
    tv (reveal p <$> withSnapshot p d e base dummy direct embed) sim ≤ deviceLoss := by
  let : MeasurableSpace (Retained p GT) := ⊤
  refine (measureETVDist_congr (retained_snapshot p d e base direct dummy embed)
    EvalDistEq.rfl).trans_le ?_
  exact retainedSimulation p d e base coins direct span

include gen in
theorem snapshotTwoDevices :
    tv (reveal p <$> withSnapshot p d e base dummy direct embed)
       (reveal p <$> withSnapshot p d' e base dummy' direct embed) ≤ deviceLoss + deviceLoss := by
  let : MeasurableSpace (Retained p GT) := ⊤
  refine (measureETVDist_congr (retained_snapshot p d e base direct dummy embed)
    (retained_snapshot p d' e base direct dummy' embed)).trans_le ?_
  exact retainedTwoDevices p d e base coins direct d' gen

end DeviceBinding.PSFour.Typed.Six
