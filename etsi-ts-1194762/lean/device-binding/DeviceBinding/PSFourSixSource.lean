-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CredentialDeviceOrigin
import DeviceBinding.CredentialDeviceSupported
import DeviceBinding.PSFourSixSetup
import DeviceBinding.MixedDecoration

/-! # A supported six-coordinate run with all original openings and reads -/

namespace DeviceBinding.PSFour.Six
open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open G9 CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
variable (p : Parameters) (n : Nonce)
local notation "Base" => Parameters.base p policy.readDisclosed n
local notation "Codec" => G9.deviceCodec Base
local notation "S" => setup p n

open G1 G2 OracleComp OracleSpec ENNReal
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (d : {s : P256Scalar // s ≠ 0}) (ex : BLSScalar)

local notation "Output" => RegisteredWireOutput Base date p.pm p.digest
local notation "O" => (fun o : Output => RegisteredWireOutput.original o)
local notation "D" => runtimeDevicePort Base O
local notation "ctx" => Parameters.context p policy.readDisclosed n
local notation "pub" => Parameters.publicData p policy.readDisclosed n
local notation "w" => credential d p.gen p.domain p.x ex
local notation "Wire" => WireObservation 4 cfg
local notation "W" => (fun o : Output => RegisteredWireOutput.width o)
local notation "V" => registeredScalarPorts Base e p.bp₂ O W date p.pm (originalScalarReads Base date p.pm p.digest)
local notation "M" => (deviceSignatureRepresentative ∘ p.digest)
local notation "keyAt" => keys Codec V D
local notation "checkAt" => nativeCheckAt (profile := Profile.sharedBit) Codec V D
  p256_order_annihilates M p.ped tomGT tomHT
local notation "Answer" => MixedChallenge Profile.sharedBit 4 cfg.reps cfg.bc
local notation "verdict" => nativeAccepts (profile := Profile.sharedBit) Codec V D
  p256_order_annihilates M p.ped tomGT tomHT (fun _ => true) (fun _ => True)
local notation "P" => Setup.setting (profile := Profile.sharedBit) S e


def Source (z : Wire) (o : Output) (r : Fin 6 → BLSScalar) (a : Fin 4 → Answer)
    (last : CanonicalFourSlot.Key → Option Answer) : Prop :=
  z ∈ support ((pub).wallet w) ∧
  (∃ env input, z.1 = some (env,input) ∧
    readRegisteredWireOutput Base date p.pm p.digest (ctx).request env input = some o) ∧
  PreparedSource.yielded pub w r z ∧
  o.request.nonce = n.val ∧
  PS.commitments p.ped id (messages d) r =
    (BbsPortStatement.ofNative 6 6 o.output.bbs.statement).commitments ∧
  (a,last) ∈ support ((simulateQ roImpl (collectMixed (fun i => keyAt i o))).run z.2) ∧
  (∀ i, last (keyAt i o) = some (a i)) ∧
  (∀ i v, z.2 i = some v → last i = some v) ∧
  verdict o (fun i => mixedReply (keyAt i o) (a i)) = true

theorem reached (ok : p.Signable d ex)
    (z : Wire) (hz : z ∈ support ((pub).wallet w))
    (hv : true ∈ support (verifyWalletObservation ctx p.bp₂ p.digest e z)) :
    ∃ o r a last, Source p n e d ex z o r a last := by
  obtain ⟨env,input,o,a,hf,hp,⟨⟨ar,last⟩,hr,rfl⟩,ha⟩ :=
    CredentialDevice.reachesNative ctx e p.bp₂ p.digest z hv
  obtain ⟨hn,r,hy,points⟩ := PreparedSource.actual pub w p.x e
    (by change ∀ v ∈ ([] : List Octets), v.length ≤ 4096; simp)
    (p.admitted policy.readDisclosed n d ex ok)
    (p.registered policy.readDisclosed n d ex) o hp z hz hf
  obtain ⟨reads,growth⟩ := collectMixed_run_support (fun i => keyAt i o) z.2 hr
  exact ⟨o,r,ar,last,hz,⟨env,input,hf,hp⟩,hy,hn,points.symm,hr,reads,growth,ha⟩

theorem exists_source (ok : p.Signable d ex)
    (salts : FourWalletRetry.DigestBound ctx p.digest) :
    ∃ z o r a last, Source p n e d ex z o r a last := by
  obtain ⟨z,hz,hv⟩ := CredentialDevice.six_reachable e p n d ex ok salts
  exact ⟨z,reached p n e d ex ok z hz hv⟩

end DeviceBinding.PSFour.Six
