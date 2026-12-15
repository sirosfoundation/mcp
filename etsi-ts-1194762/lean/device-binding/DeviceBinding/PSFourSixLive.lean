-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourSixLiveInput
import DeviceBinding.PSFourHolderTrace
import DeviceBinding.PSFourSixInterop

/-! # The real PS issuance prefix suffices for the three-port test

The prefix contains a single successful issuance, with an issuer draw
and key sampled inside the experiment. The second stage illustrated
here supplies the original registered native data and replies separately.
This is not a new game with a PS credential on a BBS byte wire. -/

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

def compatibleHolder (sk : PS.Secret BLSScalar 6) (holder : PSDate.Holder 6 RawIssuerMessage)
    (log : List (Fin 6 → RawIssuerMessage)) : Prop :=
  let v := ports p n o
  let q := v.announcement holder ρ t mask e
  let u := v.answer holder r ρ t mask (left q).1
  let b := Fin.cases (motive := fun _ : Fin 4 => Answer) (left q) (fun j => a j.succ)
  (S).AcceptsPacket e encodeNonce (sk,log,n,u,b) ∧
  (∀ i, Sum.elim (some ∘ left) last ((S).keys e u i) = some (b i)) ∧
  ((S).keys e u 0 = Sum.inl q) ∧
  (∀ i : Fin 3, (S).keys e u i.succ = Sum.inr (keyAt i.succ o))

theorem live (z : Wire) (source : Source p n e d ex z o r a last)
    {sk : PS.Secret BLSScalar 6} {holder : PSDate.Holder 6 RawIssuerMessage}
    {cache : Cache (PSFour.Address GT 6 6 0) Answer}
    {log : List (Fin 6 → RawIssuerMessage)}
    (supported : (sk,holder,cache,log) ∈ support askOnce) :
    log = [rawMessages d] ∧ cache = (fun _ => none) ∧
    PS.verify e p.bp₂ holder.key (messages d) holder.signature ∧
    compatibleHolder p n e o r a last ρ t mask left sk holder log := by
  obtain ⟨_,hl,hc,v,_,hw,hm,_,sigOK⟩ :=
    HolderPorts.supportedStart S (rawMessages d) after e base (raw_admitted d) supported
  refine ⟨hl,hc,?_,?_⟩
  · rw [hm] at sigOK
    change PS.verify e p.bp₂ holder.key (policy.encode ∘ rawMessages d) holder.signature at sigOK
    rw [show policy.encode ∘ rawMessages d = messages d from raw_encode d] at sigOK
    exact sigOK
  · change holder = issued p sk d base v at hw
    rw [hl,hw]
    unfold compatibleHolder
    dsimp only
    rw [query_eq, answer_eq]
    exact reuse p n e d ex o r a last z source sk (signingPoint base v) ρ t mask left

end DeviceBinding.PSFour.Six
