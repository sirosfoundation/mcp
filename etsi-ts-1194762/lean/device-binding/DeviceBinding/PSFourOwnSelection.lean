-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnCachePrivacy

/-! # Select the enrolled scalar from the sampled public issuer key before issuance -/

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

local notation "C₃" => scalar p
local notation "J" => PSDate.Config.signer (PSDatePm.Config.toConfig (scalar p)) e base
local notation "X" => Setup.pair (profile := Profile.sharedBit) S e
abbrev PickDevice := PS.Public BlsG2 6 → ProbComp {s : P256Scalar // s ≠ 0}
variable (choose : PickDevice) (nonce : ProbComp PluginNonce) (direct : Bool)
open Socket.Credential.Session MeasureTheory

/-- Selection sees only the newly generated issuer public key. It is
before the signing call, nonce, opening draws and every wallet read. -/
noncomputable def selectedRun : ProbComp (Retained p GT) := do
  let k ← (J).keyGen
  let pk := PS.publicKey p.base k
  let a ← choose pk
  let (w, c, _) ← (simulateQ ((J).onlinePhase k (X).frame.enc (X).frame.admits)
    (HolderPorts.ask (rawMessages a) pk)).run ((fun _ => none),[])
  let i ← nonce
  let z ← (simulateQ roImpl (phase p a i e w direct)).run c
  pure (pk,i,z)

theorem selected_law :
    selectedRun p e base choose nonce direct = (do
      let k ← (J).keyGen
      let pk := PS.publicKey p.base k
      let a ← choose pk
      let v ← (J).draw k
      let w := (C₃).toConfig.issuedHolder base (rawMessages a) k v
      let i ← nonce
      let z ← (simulateQ roImpl (phase p a i e w direct)).run (fun _ => none)
      pure (pk,i,z)) := by
  classical
  unfold selectedRun
  refine bind_congr fun k => ?_
  refine bind_congr fun a => ?_
  have allowed : (X).frame.admits (rawMessages a) := raw_admitted a
  simp only [HolderPorts.ask,simulateQ_bind,simulateQ_spec_query,simulateQ_pure,
    StateT.run_bind,StateT.run_pure,bind_assoc,pure_bind]
  simp only [FreshSigner.onlinePhase,StateT.run,ite_eq_left allowed,bind_assoc,pure_bind]
  rfl

theorem selected_fixed :
    selectedRun p e base (fun _ => pure d) nonce direct = retainedRun p d e base nonce direct := by
  rw [selected_law,retained_law]
  simp only [pure_bind]

end DeviceBinding.PSFour.Typed.Six
