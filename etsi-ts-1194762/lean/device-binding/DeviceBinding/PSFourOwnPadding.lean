-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnEndpoint

/-! # Eliminate any inhabited-packet premise for the diagnostic marker -/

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

/- A fixed filler is available before the actual key, user, nonce,
and wallet randomness are sampled. No target holder is an input. -/
include e base in
theorem padding_exists (salt : SaltBound p n) : Nonempty (registered p).Packet := by
  let fixedDevice : {s : P256Scalar // s ≠ 0} := ⟨1,one_ne_zero⟩
  have covered : ∀ i ∈ support (pure n : ProbComp _), SaltBound p i := by
    simpa only [support_pure,Set.mem_singleton_iff,forall_eq] using salt
  obtain ⟨u,hu,ok⟩ := liveExists p fixedDevice e base (pure n) true covered
  have sent := ((liveFour p fixedDevice e base (pure n) true covered).2.1 u hu).mp ok
  cases eq : u.2 with
  | none => exact (sent eq).elim
  | some packet => exact ⟨packet.1⟩

end DeviceBinding.PSFour.Typed.Six
