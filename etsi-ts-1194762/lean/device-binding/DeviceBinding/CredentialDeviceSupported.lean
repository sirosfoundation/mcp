-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1WalletCompleteness
import DeviceBinding.FourWalletJoint
import DeviceBinding.FourWalletIssuance

/-! # A supported input for the actual typed native device verifier

Keep the entire wallet output, its read and the actual mixed replies.
In particular the input for the port test need not be provided as a
valid transcript by an external premise. -/

namespace DeviceBinding.CredentialDevice
open AcceptedTranscript AcceptedTranscript.G1
open G9 CanonicalFourSlot G2 Socket OracleComp OracleSpec ENNReal MeasureTheory

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000

variable {L N U k limbs : ℕ} {base : BbsEphRequest limbs N L}
    {date : DateRangePortConfig N} {pm : PolynomialPseudonymPortConfig N k}
    (ctx : RegisteredFrameContext base date pm)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (bp : BlsG2) (digest : ByteArray → BindingDigest)

local notation "Wire" => WireObservation limbs base.transfer
local notation "Output" => RegisteredWireOutput base date pm digest
local notation "O" => (fun o : Output => RegisteredWireOutput.original o)
local notation "W" => (fun o : Output => RegisteredWireOutput.width o)
local notation "V" => registeredScalarPorts base pairing bp O W date pm (originalScalarReads base date pm digest)
local notation "D" => runtimeDevicePort base O
local notation "M" => (deviceSignatureRepresentative ∘ digest)
local notation "keyAt" => keys (deviceCodec base) V D
local notation "checkAt" => nativeCheckAt (profile := Profile.sharedBit) (deviceCodec base) V D
  p256_order_annihilates M base.pedersen tomGT tomHT
local notation "Answer" => MixedChallenge Profile.sharedBit limbs base.transfer.reps base.transfer.bc
local notation "verdict" => nativeAccepts (profile := Profile.sharedBit) (deviceCodec base) V D
  p256_order_annihilates M base.pedersen tomGT tomHT (fun _ => true) (fun _ => True)


theorem reachesNative (z : Wire)
    (ok : true ∈ support (verifyWalletObservation ctx bp digest pairing z)) :
    ∃ env input, ∃ (o : Output) (answers : Fin 4 → Answer),
      z.1 = some (env,input) ∧
      readRegisteredWireOutput base date pm digest ctx.request env input = some o ∧
      answers ∈ Prod.fst '' support ((simulateQ roImpl (collectMixed
        (fun i => keyAt i o))).run z.2) ∧
      verdict o (fun i => mixedReply (keyAt i o) (answers i)) = true := by
  rcases z with ⟨_ | ⟨env,input⟩,cache⟩
  · simp [verifyWalletObservation] at ok
  cases h : readRegisteredWireOutput base date pm digest ctx.request env input with
  | none => simp [verifyWalletObservation,verifyHonestWire,h] at ok
  | some o =>
    simp only [verifyWalletObservation,verifyHonestWire,h,StateT.run_bind,StateT.run_pure,
      support_map,mem_support_bind_iff,support_pure,Set.mem_singleton_iff,Set.mem_image] at ok
    obtain ⟨_,⟨⟨replies,last⟩,hr,rfl⟩,ver⟩ := ok
    exact ⟨env,input,o,replies,rfl,h,⟨(replies,last),hr,rfl⟩,ver⟩

open FourWallet

theorem six_reachable (p : Parameters) (n : Nonce)
    (d : {s : P256Scalar // s ≠ 0}) (e : BLSScalar)
    (ok : p.Signable d e)
    (salts : FourWalletRetry.DigestBound (p.context policy.readDisclosed n) p.digest) :
    ∃ z ∈ support ((p.publicData policy.readDisclosed n).wallet (credential d p.gen p.domain p.x e)),
      true ∈ support (verifyWalletObservation (p.context policy.readDisclosed n) p.bp₂ p.digest pairing z) := by
  have bound := (p.simultaneous policy.readDisclosed n d e pairing ok salts).1
  have lt := bound.trans_lt (ENNReal.inv_lt_one.mpr (one_lt_pow₀ (by norm_num) (by decide)))
  by_contra miss
  apply lt.ne
  apply prEvent_eq_one_of_forall_mem_support
  intro b hb
  rw [mem_support_bind_iff] at hb
  obtain ⟨z,hz,hb⟩ := hb
  cases b
  · rfl
  · exact (miss ⟨z,hz,hb⟩).elim

end DeviceBinding.CredentialDevice
