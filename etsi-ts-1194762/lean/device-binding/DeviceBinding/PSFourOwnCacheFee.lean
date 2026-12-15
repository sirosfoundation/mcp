-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnRetainedRun
import DeviceBinding.PSFourOwnAverage

/-! # Lift a public simulator to the actual issuance and retained wallet-cache experiment -/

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
abbrev CacheSimulator (p : Provision) (GT : Type) :=
  PS.Public BlsG2 6 → PluginNonce → ProbComp ((Option (ReadPacket p) × Cache (PSFour.Address GT 6 6 0) (Reply 4)))

variable (nonce : ProbComp PluginNonce) (direct : Bool)
    (sampler : CacheSimulator p GT)
open Socket.Credential.Session MeasureTheory

/-- The public sampler is passed only the issuer's public key and the
request nonce. The key generation experiment is the original one. -/
noncomputable def sampleRetained : ProbComp (Retained p GT) := do
  let k ← (J).keyGen
  let pk := PS.publicKey p.base k
  let i ← nonce
  let y ← sampler pk i
  pure ((pk,i,y))

theorem cache_fee (fee : ℝ≥0∞)
    (branch : ∀ i ∈ support nonce, ∀ k : PS.Secret BLSScalar 6, ∀ v : BLSScalarˣ,
      let w := (C₃).toConfig.issuedHolder base (rawMessages d) k v
      tv ((simulateQ roImpl (phase p d i e w direct)).run (fun _ => none))
        (sampler (PS.publicKey p.base k) i) ≤ fee) :
    tv (retainedRun p d e base nonce direct) (sampleRetained p e base nonce sampler) ≤ fee := by
  let : MeasurableSpace (Retained p GT) := ⊤
  rw [retained_law]
  unfold sampleRetained
  refine mix_tv _ _ _ fun k => ?_
  refine (measureETVDist_congr EvalDistEq.rfl (EvalDistEq.bind_const ((J).draw k) _).symm).trans_le ?_
  refine mix_tv _ _ _ fun v => ?_
  refine (weighted nonce nonce _ _ (fun _ => fee) ?_).trans ?_
  · intro i hi
    let w := (C₃).toConfig.issuedHolder base (rawMessages d) k v
    have hb := branch i hi k v
    exact (postprocess ((simulateQ roImpl (phase p d i e w direct)).run (fun _ => none))
      (sampler (PS.publicKey p.base k) i)
      (fun y => pure ((PS.publicKey p.base k,i,y)))).trans hb
  · rw [same,zero_add]
    exact average_le _ _ fun _ _ => le_rfl

end DeviceBinding.PSFour.Typed.Six
