-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnVisible
import DeviceBinding.PSDatePmIssuerPrivacy
import DeviceBinding.PSDatePmBoundAdaptive

/-! # The actual signing step and the public issuer marginal -/

namespace DeviceBinding.PSFour.Typed.Six

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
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

local notation "J" => PSDate.Config.signer (PSDatePm.Config.toConfig (scalar p)) e base
local notation "C₃" => scalar p
local notation "Oracle₃" => PSDatePm.Address GT 6 6 0
local notation "Cache₃" => PSDatePm.Config.Table GT 6 6 0
local notation "View₃" => PSDatePm.Config.View GT 6 6 0 1 RawIssuerMessage
open PSDatePm.BoundSession

theorem draw_law :
    issue p e base (rawMessages d) = (do
      let k ← (J).keyGen
      let v ← (J).draw k
      pure (k,(C₃).toConfig.issuedHolder base (rawMessages d) k v,(fun _ => none),[rawMessages d])) := by
  classical
  unfold issue
  apply bind_congr
  intro k
  have allowed : ((S).pair (profile := Profile.sharedBit) e).frame.admits (rawMessages d) := raw_admitted d
  simp only [HolderPorts.ask,simulateQ_bind,simulateQ_spec_query,simulateQ_pure,
    StateT.run_bind,StateT.run_pure,bind_assoc,pure_bind]
  simp only [FreshSigner.onlinePhase,StateT.run,ite_eq_left allowed,bind_assoc,pure_bind]
  rfl

/-- The actual public issuer marginal does not depend on the enrolled
device or the freshly sampled signing draw. -/
theorem publicKeys :
    (fun z => z.2.1.key) <$> issue p e base (rawMessages d) =ᵈ (C₃).toConfig.publicKeys := by
  rw [draw_law,PSDate.Config.publicKeys]
  simp only [map_bind,map_pure]
  rw [map_eq_bind_pure_comp]
  refine EvalDistEq.bind_right _ fun k => ?_
  exact EvalDistEq.bind_const ((J).draw k) (pure (PS.publicKey p.base k))

end DeviceBinding.PSFour.Typed.Six
