-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnDispatchLaw

/-! # Switch the device under a single continuation common to every valid holder -/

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
omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem triple_points (x : ScalarView GT) (hx : x ∈ support (threeWords p n e w t)) :
    x.1.1.commitments = points := by
  simp only [threeWords,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hx
  obtain ⟨a,_,b,_,c,_,rfl⟩ := hx
  change PS.commitments p.pg id (policy.encode ∘ w.record) t.two.opening = _
  rw [rec₁,show policy.encode ∘ rawMessages d = messages d from raw_encode d]

include rec₁ in
theorem prepared_privacy :
    tv (device p d n t.two.opening >>= finishView p n e points w t)
      (threeWords p n e w t >>= simulateAfter p n) ≤ deviceLoss := by
  let : MeasurableSpace (Option (Final p GT)) := ⊤
  let read := fun z : PublicAttempt p n points =>
    threeWords p n e w t >>= dispatchPublic p n points z
  have real : device p d n t.two.opening >>= finishView p n e points w t =ᵈ
      device p d n t.two.opening >>= read :=
    EvalDistEq.bind_congr_of_support _ (dispatch_law p d n e w t rec₁)
  have ideal : simulatedDevice p n points >>= read =ᵈ
      threeWords p n e w t >>= simulateAfter p n := by
    refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
    refine EvalDistEq.bind_congr_of_support _ fun s hs => ?_
    let F (v : Fin 6 → BlsG1) :=
      simulatedDevice p n v >>= fun z => dispatchPublic p n v z s
    change F points =ᵈ F s.1.1.commitments
    rw [triple_points p d n e w t rec₁ s hs]
  refine (measureETVDist_congr real ideal.symm).trans_le ?_
  exact (postprocess _ _ read).trans (device_to_public p d n t.two.opening)

end DeviceBinding.PSFour.Typed.Six
