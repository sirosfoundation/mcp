-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourSixLive
import DeviceBinding.PSFourSixFrequency
import Socket.Proofs.Unforge.Main

/-! # Availability of the live four-entry interoperability test

There is no conditioning on success. A fixed registration is used for
the PS prefix. After the signing oracle closes, sample a nonce and run
the registered source wallet. The event concerns the existence of
compatible native inputs on this joint draw. It does not sample a new
PS wire or prescribe a distribution on its transcript. -/

namespace DeviceBinding.PSFour.Six
open Star Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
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


variable (o : RegisteredWireOutput (p.base policy.readDisclosed n) date p.pm p.digest)
    (r : Fin 6 → BLSScalar) (a : Fin 4 → MixedChallenge Profile.sharedBit 4 cfg.reps cfg.bc)
    (last : CanonicalFourSlot.Key → Option (MixedChallenge Profile.sharedBit 4 cfg.reps cfg.bc))

variable (ρ : BLSScalarˣ) (t : BLSScalar) (mask : PS.Secrets BLSScalar 6 6)
    (left : (PSDate.Core 6 6 0 × PSDate.First GT 6 0) →
      MixedChallenge Profile.sharedBit 4 cfg.reps cfg.bc)
    (base : {b : BlsG1 // b ≠ 0}) [DecidableEq (PSFour.Address GT 6 6 0)]
    (after : PSDate.Holder 6 RawIssuerMessage → Nonce →
      OracleComp (ProverSpec (PSFour.Address GT 6 6 0) (MixedChallenge Profile.sharedBit 4 cfg.reps cfg.bc))
        (Setup.Packet (setup p n)))
local notation "askOnce" => HolderPorts.issuancePrefix S (rawMessages d) after e base


abbrev Prefix (GT : Type) := PS.Secret BLSScalar 6 × PSDate.Holder 6 RawIssuerMessage ×
  Cache (PSFour.Address GT 6 6 0) Answer × List (Fin 6 → RawIssuerMessage)

def Available (x : Prefix GT) (z : Wire) : Prop :=
  x.2.2.2 = [rawMessages d] ∧ x.2.2.1 = (fun _ => none) ∧
  PS.verify e p.bp₂ x.2.1.key (messages d) x.2.1.signature ∧
  ∃ o r a last, Source p n e d ex z o r a last ∧
    ∀ ρ t mask left, compatibleHolder p n e o r a last ρ t mask left x.1 x.2.1 x.2.2.2

theorem available_of_common {x : Prefix GT} (hx : x ∈ support askOnce)
    {z : Wire} (hz : Common p n e d ex z) : Available p n e d ex x z := by
  obtain ⟨sk,holder,cache,log⟩ := x
  obtain ⟨o,r,a,last,hs,_⟩ := hz
  obtain ⟨_,hl,hc,v,_,hw,hm,_,sigOK⟩ :=
    HolderPorts.supportedStart S (rawMessages d) after e base (raw_admitted d) hx
  refine ⟨hl,hc,?_,o,r,a,last,hs,?_⟩
  · rw [hm] at sigOK
    change PS.verify e p.bp₂ holder.key (policy.encode ∘ rawMessages d) holder.signature at sigOK
    rw [show policy.encode ∘ rawMessages d = messages d from raw_encode d] at sigOK
    exact sigOK
  · intro ρ t mask left
    exact (live p n e d ex o r a last ρ t mask left base after z hs hx).2.2.2

variable (drawNonce : ProbComp Nonce)

noncomputable def testRun : ProbComp (Prefix GT × Nonce × Wire) :=
  askOnce >>= fun x =>
  drawNonce >>= fun n' =>
  (fun z => (x,n',z)) <$> (p.publicData policy.readDisclosed n').wallet w

theorem unavailable_le (ok : p.Signable d ex)
    (salts : ∀ i ∈ support drawNonce,
      FourWalletRetry.DigestBound (p.context policy.readDisclosed i) p.digest) :
    Pr{let v ← testRun p n e d ex base after drawNonce}[
      ¬ Available p v.2.1 e d ex v.1 v.2.2] ≤ (2 ^ 123 : ℝ≥0∞)⁻¹ := by
  unfold testRun
  apply Socket.prEvent_bind_le_of_support
  intro x hx
  apply Socket.prEvent_bind_le_of_support
  intro i hi
  erw [prEvent_map]
  apply le_trans _ (no_common_bound p i e d ex ok (salts i hi))
  apply prEvent_mono
  intro z miss common
  exact miss (available_of_common p i e d ex base after hx common)

end DeviceBinding.PSFour.Six
