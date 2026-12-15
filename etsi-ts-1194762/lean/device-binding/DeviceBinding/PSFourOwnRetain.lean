-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnDispatchLaw
import DeviceBinding.PSFourOwnPhase

/-! # Retain the complete pre-verification table even when the device stops -/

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

variable (points : Fin 6 → BlsG1)
local notation "localC" => localDevice (cfg := cfg) request domain points p.pg 128 32 p.digest n
local notation "width" => count (cfg := cfg) request domain points p.pg 128 32 p.digest n
abbrev WalletResult (p : Provision) (GT : Type) :=
  Option (ReadPacket p) × Cache (PSFour.Address GT 6 6 0) (Reply 4)

/-- Preserve every attempted entry even if there is no final packet. -/
noncomputable def retain (z : PublicAttempt p n points) : Option (Final p GT) → WalletResult p GT
  | none => (none, carry (widen (cfg := cfg) width z.cache))
  | some (o,a,c) => (some (o,a),c)

variable (w : PSDate.Holder 6 RawIssuerMessage) (t : (scalar p).Tape)
theorem after_retained (z : PublicAttempt p n points) :
    (simulateQ roImpl (afterDevice p n e w t points z.view)).run
      (carry (widen (cfg := cfg) width z.cache)) =
      retain p n points z <$> finishView p n e points w t z := by
  unfold afterDevice finishView
  cases recoverView request domain localC width z.view with
  | none => simp [simulateQ_pure,StateT.run_pure,retain]
  | some v =>
    simp only [lastFour,simulateQ_bind,StateT.run_bind,
      simulateQ_pure,StateT.run_pure,finish,map_bind,map_pure]
    rfl

noncomputable def dispatchRetained (z : PublicAttempt p n points) (s : ScalarView GT) :
    ProbComp (WalletResult p GT) :=
  retain p n points z <$> dispatchPublic p n points z s

noncomputable def cacheAfter (s : ScalarView GT) : ProbComp (WalletResult p GT) :=
  simulatedDevice p n s.1.1.commitments >>= fun z =>
    dispatchRetained p n s.1.1.commitments z s

noncomputable def cacheExpand : Option (ScalarView GT) → ProbComp (WalletResult p GT)
  | none => pure (none,fun _ => none)
  | some s => cacheAfter p n s

end DeviceBinding.PSFour.Typed.Six
