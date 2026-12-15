-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourSixSource
import DeviceBinding.PSFourSixTable

/-! # A common registered source for two typed credential checks

The same original, private preparation, native proof ports, and mixed
replies work for every PS signing key, nonzero signing draw, mask and
PS oracle. Only the BBS branch is read from serialized credentials.
This test retains the original device message, with its existing context. -/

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


variable (o : RegisteredWireOutput (p.base policy.readDisclosed n) date p.pm p.digest)
    (r : Fin 6 → BLSScalar) (a : Fin 4 → MixedChallenge Profile.sharedBit 4 cfg.reps cfg.bc)
    (last : CanonicalFourSlot.Key → Option (MixedChallenge Profile.sharedBit 4 cfg.reps cfg.bc))

def Reusable : Prop :=
  ∀ (sk : PS.Secret BLSScalar 6) (h : {b : BlsG1 // b ≠ 0}) (ρ : BLSScalarˣ)
    (t : BLSScalar) (mask : PS.Secrets BLSScalar 6 6)
    (left : (PSDate.Core 6 6 0 × PSDate.First GT 6 0) → Answer),
  let q := precommit p n o sk d h ρ t mask e
  let pi := response sk d h r ρ t mask (left q).1
  let u := packet p n o (PS.publicKey p.bp₂ sk) pi
  let b := Fin.cases (motive := fun _ : Fin 4 => Answer) (left q) (fun j => a j.succ)
  (S).AcceptsPacket e encodeNonce (sk,[rawMessages d],n,u,b) ∧
  (∀ i, Sum.elim (some ∘ left) last ((S).keys e u i) = some (b i)) ∧
  ((S).keys e u 0 = Sum.inl q) ∧
  (∀ i : Fin 3, (S).keys e u i.succ = Sum.inr (keyAt i.succ o))

theorem reuse (z : Wire) (source : Source p n e d ex z o r a last) :
    Reusable p n e d o r a last := by
  obtain ⟨_,_,_,hn,points,_,reads,_,accepts⟩ := source
  exact fun sk h ρ t mask left =>
    onTable p n o sk d h r ρ t mask e a left last points reads accepts hn

def Common (z : Wire) : Prop :=
  ∃ o r a last, Source p n e d ex z o r a last ∧ Reusable p n e d o r a last

theorem supported (ok : p.Signable d ex) (z : Wire)
    (hz : z ∈ support ((pub).wallet w))
    (hv : true ∈ support (verifyWalletObservation ctx p.bp₂ p.digest e z)) :
    Common p n e d ex z := by
  obtain ⟨o,r,a,last,hs⟩ := reached p n e d ex ok z hz hv
  exact ⟨o,r,a,last,hs,reuse p n e d ex o r a last z hs⟩

theorem interoperability (ok : p.Signable d ex)
    (salts : FourWalletRetry.DigestBound ctx p.digest) :
    ∃ z, Common p n e d ex z := by
  obtain ⟨z,hz,hv⟩ := CredentialDevice.six_reachable e p n d ex ok salts
  exact ⟨z,supported p n e d ex ok z hz hv⟩

end DeviceBinding.PSFour.Six
