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

/-! # The self-play portion of the registered reduction sum

Each trial constructs its own registration and issuer signing instance.
The plugin score is always evaluated using that same public instance. -/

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

variable (a : K)
local notation "pkNow" => ConfiguredBbsSigningKey.publicKey (key a)
local notation "installed" => (install base bp2 requestAt pkNow)
local notation "Output" => RegisteredWireOutput installed date pm digest
local notation "O" => (fun o : Output => RegisteredWireOutput.original o)
local notation "W" => (fun o : Output => RegisteredWireOutput.width o)

local notation "R" => originalScalarReads installed date pm digest
local notation "V" => registeredScalarPorts installed pairing bp2 O W date pm R
local notation "D" => runtimeDevicePort installed O
local notation "C" => runtimeBbsCorePort installed pairing bp2 O W (pure a) key sign pkNow rfl nondegenerate
local notation "P" => registeredPlugins installed pairing bp2 O W date pm R
local notation "X" => socket (profile := profile) (deviceCodec installed) V D p256_order_annihilates messageHash
  base.pedersen tomGT tomHT (fun _ => true) C P
local notation "Disclosed" => runtimeRawDisclosed installed O policy
local notation "Decorate" => decorateOriginalUnforgeAdv (keys (deviceCodec installed) V D)

noncomputable def relationTrial : ProbComp Bool :=
  relExp (allGens base.generators base.pedersen)
    (rRelFA X policy.encode policy.admits (Decorate (A pkNow)) (q₂+4))

noncomputable def collisionTrial : ProbComp Bool :=
  collExp policy.encode (rCollFA X policy.encode policy.admits
    (Decorate (A pkNow)) (q₂+4) (Disclosed ∘ Prod.fst))

noncomputable def pluginTrial (p : Fin 3) : ProbComp Bool :=
  brkExp X p (rBrkFA X policy.encode policy.admits (Decorate (A pkNow)) (q₂+4) p)

omit [Fintype Nonce] in
theorem registered_local_terms :
    (Tr a).terms =
      adv (forgeExp ((base.issuerSetup bp2).issuerModel (pure a) key sign) base.generators
        (rForgeFA X policy.encode policy.admits (Decorate (A pkNow)) (q₂+4))) +
      adv (keyExp ((base.issuerSetup bp2).issuerModel (pure a) key sign)
        (rKeyFA X policy.encode policy.admits (Decorate (A pkNow)) (q₂+4))) +
      adv (relationTrial base date pm digest pairing bp2 requestAt messageHash key sign nondegenerate policy A q₂ a) +
      adv (collisionTrial base date pm digest pairing bp2 requestAt messageHash key sign nondegenerate policy A q₂ a) +
      ∑ p, adv (pluginTrial base date pm digest pairing bp2 requestAt messageHash key sign nondegenerate policy A q₂ a p) :=
  rfl

end DeviceBinding.AcceptedTranscript.G9.Indexed
