-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9IndexedWitness

/-! The retained wire shows the issuer, domain, context and nonce used by
the accepted execution, including the nonce that stayed out of the context. -/

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9
open Star Socket CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3000000

variable {limbs coreCount L k : Nat} (base : BbsEphRequest limbs coreCount L)
variable (date : DateRangePortConfig coreCount) (pm : PolynomialPseudonymPortConfig coreCount k)
variable (digest : ByteArray → BindingDigest)
local notation "Output" => RegisteredWireOutput base date pm digest
local notation "O" => (fun o : Output => RegisteredWireOutput.original o)
local notation "W" => (fun o : Output => RegisteredWireOutput.width o)

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable {profile : Profile} (messageHash : ByteArray → P256Scalar)
variable {K : Type} (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
variable (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
variable (issuer : ConfiguredBbsPublicKey (base.issuerSetup bp2)) (point : issuer.point = base.issuer)
variable (nondegenerate : ∀ x : BlsG1, pairing x bp2 = 0 → x = 0)
variable {Nonce : Type} [SampleableType Nonce] [Fintype Nonce]
variable (policy : RegisteredIssuerPolicy L) (encodeNonce : Nonce → ByteArray)

local notation "R" => originalScalarReads base date pm digest
local notation "V" => registeredScalarPorts base pairing bp2 O W date pm R
local notation "D" => runtimeDevicePort base O
local notation "C" => runtimeBbsCorePort base pairing bp2 O W keyGen key sign issuer point nondegenerate
local notation "P" => registeredPlugins base pairing bp2 O W date pm R
local notation "Answer" => MixedChallenge profile limbs base.transfer.reps base.transfer.bc
local notation "Decorated" => Output × (Fin 4 → Answer)
local notation "S" => setting (profile := profile) (deviceCodec base) V D p256_order_annihilates messageHash
  base.pedersen tomGT tomHT (fun _ => true)
local notation "X" => socket (profile := profile) (deviceCodec base) V D p256_order_annihilates messageHash
  base.pedersen tomGT tomHT (fun _ => true) C P
local notation "Model" => BbsIssuerSetup.issuerModel (base.issuerSetup bp2) keyGen key sign
local notation "SlotNonce" => registeredSlotNonce base pairing bp2 O W date pm R
local notation "Binds" => directNonce encodeNonce SlotNonce
local notation "Disclosed" => runtimeRawDisclosed base O policy
local notation "Adv" => UnfAdv Key Answer BLSScalar BlsG1 RawIssuerMessage Nonce Output
  (ConfiguredBbsPublicKey (base.issuerSetup bp2)) L
local notation "Decorate" => decorateOriginalUnforgeAdv (keys (deviceCodec base) V D)
local notation "Siblings" => (fun i : Fin 4 => Proof (profile := profile) (deviceCodec base) V i)
local notation "Recovered" => K × List (Fin L → RawIssuerMessage) × Nonce × ExtOut Decorated Siblings
local notation "DeviceLimbs" => (fun M : Fin L → RawIssuerMessage =>
  List.ofFn (fun j => ZMod.val (policy.encode (M (base.layout.layout.limbsSignedIndex j)))))

local notation "Accepted" => realLayoutOriginalAccepted (profile := profile) base date pm digest pairing bp2
  messageHash keyGen key sign issuer point nondegenerate encodeNonce
omit [SampleableType Nonce] [Fintype Nonce] in
theorem accepted_originalNonce (x : K) (n : Nonce) (o : Decorated)
    (h : Accepted x n o) :
    o.1.request.nonce = encodeNonce n := by
  have hn := h.2.2 0
  unfold directNonce at hn
  rw [registeredSlotNonce_original base pairing bp2 O W date pm R messageHash (fun _ => true)
    o.1 o.2 0] at hn
  exact Option.some.inj hn

end DeviceBinding.AcceptedTranscript.G9
