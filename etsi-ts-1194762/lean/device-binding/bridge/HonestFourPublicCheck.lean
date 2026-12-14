-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1PriorStages
import DeviceBinding.G1WalletCompleteness
import DeviceBinding.G9PhysicalReadback


open OracleComp OracleSpec Socket Star

namespace DeviceBinding.AcceptedTranscript.G2

open G9 CanonicalFourSlot SharedShaXmd SharedShaReplay
set_option maxRecDepth 10000

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

variable {limbs coreCount L k : Nat}
variable {base : BbsEphRequest limbs coreCount L}
variable {date : DateRangePortConfig coreCount} {pm : PolynomialPseudonymPortConfig coreCount k}
variable (digest : ByteArray → BindingDigest)
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable {profile : Profile}

local notation "messageHash" => (InnerDigestSigning.p256Representative ∘ digest)
local notation "Output" => RegisteredWireOutput base date pm digest
local notation "O" => (fun o : Output => RegisteredWireOutput.original o)
local notation "W" => (fun o : Output => RegisteredWireOutput.width o)
local notation "V" => registeredScalarPorts base pairing bp2 O W date pm (originalScalarReads base date pm digest)
local notation "C" => deviceCodec base
local notation "D" => runtimeDevicePort base O
local notation "S" => setting (profile := profile) C V D p256_order_annihilates messageHash
  base.pedersen tomGT tomHT (fun _ => true)
local notation "keyAt" => keys C V D
local notation "checkAt" => nativeCheckAt (profile := profile) C V D p256_order_annihilates
  messageHash base.pedersen tomGT tomHT
local notation "Answer" => MixedChallenge profile limbs base.transfer.reps base.transfer.bc
local notation "nativeVerdict" => nativeAccepts (profile := profile) C V D p256_order_annihilates messageHash
  base.pedersen tomGT tomHT (fun _ => true) (fun _ => True)


variable (shake : ByteArray → Prefix128) (fits : base.transfer.bc ≤ 384)
noncomputable def publicCache (profile : Profile) :
    Cache Key (MixedChallenge profile limbs base.transfer.reps base.transfer.bc) :=
  fun key => some (publicWord (profile := profile) base digest shake fits key)

/-- A fixed physical table determines every mixed answer, with both XMD
and the message representative evaluated on the same SHA function. -/
theorem verify_public (req : AnnexPresentationRequest) (env : Octets) (input : ByteArray)
    (o : Output) (read : readRegisteredWireOutput base date pm digest req env input = some o) :
    (verifyHonestWire (profile := profile) (base := base) (date := date) (pm := pm) digest pairing bp2
      messageHash req env input).run (publicCache digest shake fits profile) =
        pure (true,publicCache digest shake fits profile) ↔
      ∀ i, publicCheckAt (profile := profile) base date pm digest pairing bp2 shake fits i o := by
  let answers : Fin 4 → Answer := publicWords (profile := profile) base date pm digest pairing bp2 shake fits o
  have cached (i : Fin 4) : publicCache digest shake fits profile (keyAt i o) = some (answers i) := rfl
  simp only [verifyHonestWire, read, StateT.run_bind, StateT.run_pure,
    collectMixed_run_cached _ _ answers cached, pure_bind]
  simp [answers, publicWords, mixedReply_publicWord, nativeAccepts, publicCheckAt]
end DeviceBinding.AcceptedTranscript.G2
