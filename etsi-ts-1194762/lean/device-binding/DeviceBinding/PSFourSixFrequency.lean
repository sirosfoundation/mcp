-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourSixInterop

/-! # Frequency of eligible shared port tests

The probability space here is the original registered BBS wallet and
its visible output. The event is availability of the supported joint
test. It is not a run of the PS prover against a new wire verifier. -/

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


open MeasureTheory

theorem no_common_le (ok : p.Signable d ex) :
    Pr{let z ← (pub).wallet w}[¬ Common p n e d ex z] ≤
      Pr{let b ← ((pub).wallet w >>=
        verifyWalletObservation ctx p.bp₂ p.digest e)}[b = false] := by
  classical
  have restrict : Pr{let z ← (pub).wallet w}[¬ Common p n e d ex z] =
      Pr{let z ← (pub).wallet w}[z ∈ support ((pub).wallet w) ∧ ¬ Common p n e d ex z] := by
    apply prEvent_congr_of_support
    intro z hz
    simp only [hz,true_and]
  rw [restrict,prEvent_eq_tsum_ite,prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun z => ?_
  split
  next miss =>
    obtain ⟨hz,miss⟩ := miss
    have h : Pr{let b ← verifyWalletObservation ctx p.bp₂ p.digest e z}[b = false] = 1 := by
        apply prEvent_eq_one_of_forall_mem_support
        intro b hb
        cases b
        · rfl
        · exact (miss (supported p n e d ex ok z hz hb)).elim
    rw [h,mul_one]
  next => exact zero_le

theorem no_common_bound (ok : p.Signable d ex)
    (salts : FourWalletRetry.DigestBound ctx p.digest) :
    Pr{let z ← (pub).wallet w}[¬ Common p n e d ex z] ≤ (2 ^ 123 : ℝ≥0∞)⁻¹ :=
  (no_common_le p n e d ex ok).trans
    (p.simultaneous policy.readDisclosed n d ex e ok salts).1

end DeviceBinding.PSFour.Six
