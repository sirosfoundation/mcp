-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnRestore
import DeviceBinding.PSFourOwnLatePadding
import DeviceBinding.PSFourOwnPublicDevice

/-! # One total device continuation for the entire four-proof scalar law -/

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

noncomputable def decorateAll (last : Cache Key A) (v : LocalReturn request domain cfg)
    (s : ScalarView GT) : ProbComp (Final p GT) := do
  let a ← $ᵗ Pad
  let b ← $ᵗ Pad
  let c ← $ᵗ Pad
  restoreMixed p last v s a b c

/-- This continuation is total on all simulator outputs. Every failure to
read a device return uses the same public stop. -/
noncomputable def dispatchPublic (z : PublicAttempt p n points)
    (s : ScalarView GT) : ProbComp (Option (Final p GT)) :=
  match recoverView request domain localC width z.view with
  | none => pure none
  | some v => some <$> decorateAll p (widen (cfg := cfg) width z.cache) v s

noncomputable def simulateAfter (s : ScalarView GT) : ProbComp (Option (Final p GT)) :=
  simulatedDevice p n s.1.1.commitments >>= fun z =>
    dispatchPublic p n s.1.1.commitments z s

noncomputable def expand : Option (ScalarView GT) → ProbComp (Option (Final p GT))
  | none => pure none
  | some s => simulateAfter p n s

theorem decorate_eq (last : Cache Key A) (v : LocalReturn request domain cfg)
    (w : PSDate.Holder 6 RawIssuerMessage) (t : (scalar p).Tape) :
    (do let x ← $ᵗ A
        let y ← $ᵗ A
        let z ← $ᵗ A
        restoreMixed p last v (triple p n e w t x.1 y.1 z.1) x.2 y.2 z.2) =ᵈ
      (threeWords p n e w t >>= decorateAll p last v) := by
  simp only [threeWords,bind_assoc,pure_bind]
  exact late_padding (fun x y z => restoreMixed p last v (triple p n e w t x y z))

end DeviceBinding.PSFour.Typed.Six
