-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnPublicAgreement

/-! # Verifier equality on supported cache outcomes with no statistical premise -/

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

variable (dummy : (registered p).Packet) (direct : Bool)
    {Ns : Type} (embed : Ns → PluginNonce) [SampleableType Ns]
local notation "auditRun" => withSnapshot p d e base dummy direct embed

theorem snapshot_visible_eq :
    Pr{let z ← auditRun}[accepted p e z.1] =
      Pr{let v ← expose p d <$> live p d e base (embed <$> ($ᵗ Ns)) direct}[Verifies p e v] := by
  rw [← (snapshot_visible p d e base direct dummy embed).prEvent_eq,prEvent_map]
  apply prEvent_congr_of_support
  intro z hz
  exact (submitted_cache p d e base dummy direct embed z hz).2.2.1.symm

theorem snapshot_accepted :
    Pr{let z ← auditRun}[accepted p e z.1] =
      Pr{let u ← live p d e base (embed <$> ($ᵗ Ns)) direct}[u.2 ≠ none] := by
  have law := (snapshot_original p d e base dummy direct embed).prEvent_eq
    (fun z => z.2.2.2 ≠ none)
  rw [prEvent_map,prEvent_map] at law
  refine Eq.trans ?_ (law.trans ?_)
  · apply prEvent_congr_of_support
    exact fun z hz => (submitted_cache p d e base dummy direct embed z hz).2.1
  apply prEvent_congr_of_support
  intro u _
  simp [savedPacket]

end DeviceBinding.PSFour.Typed.Six
