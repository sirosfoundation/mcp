-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.G9IndexedPublic
import DeviceBinding.G9AcceptedNonce
import DeviceBinding.G9ContextInjective

open OracleComp OracleSpec ENNReal Rewinding MeasureTheory
namespace DeviceBinding.AcceptedTranscript.G9.Indexed
open Sampled
open Star Socket CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

/-! The exact registration and verifier inputs in the extracted run.
The extra width check for the configured audience is independent of
the adversary. Its nonce field is overwritten by the verifier. -/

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


local notation "Got" => Accounted base date pm digest pairing bp2 requestAt messageHash
  key sign nondegenerate policy encodeNonce A q₂

local notation "Read" => RecoveryObservation.original

def RegisteredReturn (a : K) (z : (Tr a).Observation) : Prop :=
  let o := (Read z).1
  let cfg := requestAt (key a).publicKey
  Got a z ∧ o.request.nonce = encodeNonce (RecoveryObservation.nonce z) ∧
    o.request.audience = cfg.audience ∧ o.request.body = cfg.body ∧
    o.output.bbs.issuer = (key a).scalar • bp2 ∧
    o.output.retained.selected.credential.issuerPk = (key a).publicKey.wire ∧
    o.output.bbs.statement.domain = (key a).domain

local notation "Reg" => RegisteredReturn base date pm digest pairing bp2 requestAt messageHash
  key sign nondegenerate policy encodeNonce A q₂

omit [Fintype Nonce] in
theorem registeredReturn (a : K) (z : (Tr a).Observation)
    (wide : (requestAt (key a).publicKey).audience.length < 256 ^ 4)
    (h : (Tr a).accepted z) (got : Got a z) : Reg a z := by
  let o := (Read z).1
  obtain ⟨pk,wire,ctx,dom⟩ := selected base bp2 requestAt date pm digest (key a) o
  have req := sameRequest o.registration.widths wide ctx
  have nonce := accepted_originalNonce (profile := profile) (install base bp2 requestAt (key a).publicKey)
    date pm digest pairing bp2 messageHash (pure a) key sign (key a).publicKey rfl
    nondegenerate encodeNonce (RecoveryObservation.issuerKey z) (RecoveryObservation.nonce z)
    (Read z) h
  exact ⟨got,nonce,req.1,req.2,pk,wire,dom⟩

end DeviceBinding.AcceptedTranscript.G9.Indexed
