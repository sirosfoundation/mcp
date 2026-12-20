-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.G9IndexedRecovery
import DeviceBinding.G9SampledAdvantages

open OracleComp OracleSpec ENNReal Rewinding MeasureTheory
namespace DeviceBinding.AcceptedTranscript.G9.Indexed
open Sampled
open Star Socket CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

/-! # Public issuer clients for sampled registrations

The wallet index is the public registration. When the issuer is scored by
the challenger, the two clients only have that public input and the
external signing interface. No key sample is passed to the clients.
The remaining reductions perform their own self-play. -/

open FirstAccepting
variable {limbs coreCount L k : Nat} (base : BbsEphRequest limbs coreCount L)
  (date : DateRangePortConfig coreCount) (pm : PolynomialPseudonymPortConfig coreCount k)
  (digest : ByteArray → BindingDigest)
  {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
  (requestAt : ConfiguredBbsPublicKey (base.issuerSetup bp2) → AnnexPresentationRequest)
  {profile : Profile} (messageHash : ByteArray → P256Scalar)
  {K : Type} (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
  (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
  (nondegenerate : ∀ x : BlsG1, pairing x bp2 = 0 → x = 0)
  {Nonce : Type} [SampleableType Nonce] [Fintype Nonce]
  (policy : RegisteredIssuerPolicy L) (encodeNonce : Nonce → ByteArray)

local notation "Pub" => ConfiguredBbsPublicKey (base.issuerSetup bp2)
local notation "Answer" => MixedChallenge profile limbs base.transfer.reps base.transfer.bc
local notation "DeviceLimbs" => (fun M : Fin L → RawIssuerMessage =>
  List.ofFn (fun j => ZMod.val (policy.encode (M (base.layout.layout.limbsSignedIndex j)))))

variable (A : Client base date pm digest bp2 requestAt profile Nonce) (q₁ q₂ : Nat)

local notation "Tr" => branch base date pm digest pairing bp2 requestAt messageHash key sign nondegenerate
  policy encodeNonce A q₂

section Program
variable (pk : ConfiguredBbsPublicKey (base.issuerSetup bp2))
local notation "installed" => (install base bp2 requestAt pk)
local notation "Output" => RegisteredWireOutput installed date pm digest
local notation "O" => (fun o : Output => RegisteredWireOutput.original o)
local notation "W" => (fun o : Output => RegisteredWireOutput.width o)

local notation "R" => originalScalarReads installed date pm digest
local notation "V" => registeredScalarPorts installed pairing bp2 O W date pm R
local notation "D" => runtimeDevicePort installed O
local notation "C" => runtimeBbsCorePort installed pairing bp2 O W keyGen key sign pk rfl nondegenerate
local notation "P" => registeredPlugins installed pairing bp2 O W date pm R
local notation "X" => socket (profile := profile) (deviceCodec installed) V D p256_order_annihilates messageHash
  base.pedersen tomGT tomHT (fun _ => true) C P
local notation "Disclosed" => runtimeRawDisclosed installed O policy
local notation "Decorate" => decorateOriginalUnforgeAdv (keys (deviceCodec installed) V D)

noncomputable def forgeProgram : OracleComp (unifSpec + SignSpec BLSScalar BlsG1 L)
    ((Fin L → BLSScalar) × BlsG1 × BLSScalar) :=
  rForgeFA X policy.encode policy.admits (Decorate (A pk)) (q₂ + 4) pk

noncomputable def keyProgram : OracleComp (unifSpec + SignSpec BLSScalar BlsG1 L) BLSScalar :=
  rKeyFA X policy.encode policy.admits (Decorate (A pk)) (q₂ + 4) pk

variable {K' : Type} (draw' : ProbComp K')
  (key' : K' → ConfiguredBbsSigningKey (base.issuerSetup bp2))
  (sign' : K' → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))

omit [Fintype Nonce] in
theorem client_independent :
    forgeProgram base date pm digest pairing bp2 requestAt messageHash keyGen key sign nondegenerate policy A q₂ pk =
      forgeProgram base date pm digest pairing bp2 requestAt messageHash draw' key' sign' nondegenerate policy A q₂ pk ∧
    keyProgram base date pm digest pairing bp2 requestAt messageHash keyGen key sign nondegenerate policy A q₂ pk =
      keyProgram base date pm digest pairing bp2 requestAt messageHash draw' key' sign' nondegenerate policy A q₂ pk :=
  ⟨rfl,rfl⟩

end Program
end DeviceBinding.AcceptedTranscript.G9.Indexed
