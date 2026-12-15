-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnRetain
import DeviceBinding.PSFourOwnPreparedPrivacy

/-! # Simulate the device with every attempted cache cell preserved -/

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
local notation "C₃" => scalar p
variable (w : PSDate.Holder 6 RawIssuerMessage) (t : (scalar p).Tape)
    (rec₁ : w.record = rawMessages d)
local notation "points" => PS.commitments p.pg id (messages d) t.two.opening

include rec₁ in
theorem launch_retained :
    (simulateQ roImpl (launch p d n e w t)).run (fun _ => none) =ᵈ
      (device p d n t.two.opening >>= fun z =>
        threeWords p n e w t >>= dispatchRetained p n points z) := by
  simp only [launch,simulateQ_bind,StateT.run_bind,deviceCall_empty,bind_map_left]
  refine EvalDistEq.bind_congr_of_support _ fun z hz => ?_
  rw [after_retained]
  refine ((dispatch_law p d n e w t rec₁ z hz).map _).trans ?_
  rw [map_bind]
  exact EvalDistEq.rfl

include rec₁ in
theorem prepared_cache_privacy :
    tv ((simulateQ roImpl (launch p d n e w t)).run (fun _ => none))
      (threeWords p n e w t >>= cacheAfter p n) ≤ deviceLoss := by
  let : MeasurableSpace (WalletResult p GT) := ⊤
  let read := fun z : PublicAttempt p n points =>
    threeWords p n e w t >>= dispatchRetained p n points z
  have real := launch_retained p d n e w t rec₁
  have ideal : simulatedDevice p n points >>= read =ᵈ
      threeWords p n e w t >>= cacheAfter p n := by
    refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine EvalDistEq.bind_congr_of_support _ fun s hs => ?_
    let F (v : Fin 6 → BlsG1) :=
      simulatedDevice p n v >>= fun z => dispatchRetained p n v z s
    change F points =ᵈ F s.1.1.commitments
    rw [triple_points p d n e w t rec₁ s hs]
  refine (measureETVDist_congr real ideal.symm).trans_le ?_
  exact (postprocess _ _ read).trans (device_to_public p d n t.two.opening)

end DeviceBinding.PSFour.Typed.Six
