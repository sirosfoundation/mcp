-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchFixtureReader

namespace DeviceBinding.AnonymousEnrollment.Search

open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon

/-- The registered reader returns the original parsed observation on every completion of the
finite public replies used by the fixture. The BBS and EPH equations are for that observation. -/
theorem originalReader_of_fixtureRows {GT PK : Type} [AddCommGroup GT]
    [Module BLSScalar GT] [DecidableEq GT]
    {limbCount coreCount schemaLength : Nat} (base : BbsEphRequest limbCount coreCount schemaLength) (width : Nat)
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (req : Profile → PK → ByteArray → AnnexPresentationRequest)
    (p : Profile) (pk : PK) (nonce wire : ByteArray) (env : Octets)
    (registration : AnnexRequestRegistration base (req p pk nonce)) (out : BbsEphOutput registration.native)
    (rebuilt : singleDeviceEnvelope base wire = some env)
    (shape : (req p pk nonce).credentials.length = 1 ∧ (req p pk nonce).plugins.length = 1 ∧
      (req p pk nonce).nonce = nonce)
    (mode : DeviceRegistrationMatches width limbCount base.layout.params p base.transfer)
    (parsed : readRegisteredBbsEphOutput base (req p pk nonce) env wire = some ⟨registration, out⟩)
    (sha : ByteArray → Option BindingDigest) (shake : ByteArray → Option Prefix128)
    (domain c : Nat) (inner : BindingDigest) (reply : DeviceAnswer p limbCount base.transfer.reps base.transfer.bc)
    (read : fixtureReads sha shake (singleDevicePublicInputs (base := registration.native) p
      (mode.2.2.2.1.challengeMax.trans (by decide : 128 ≤ 384)) out) = some (some (domain, c, inner, reply)))
    (domainEq : (domain : BLSScalar) = out.bbs.statement.domain) (challengeEq : (c : BLSScalar) = out.bbs.proof.c)
    (bbs : (Agm.Bbs.fs ⟨pairing,bp2,out.bbs.issuer⟩).checks out.bbs.statement out.bbs.proof = true)
    (eph : let device := out.retained.retained.2
      checkConcreteEPH (fun _ => InnerDigestSigning.p256Representative inner)
        base.pedersen reply device.statement device.wire = true)
    (table : ByteArray → BindingDigest) (bits : ByteArray → Prefix128)
    (shaHit : ∀ k v, sha k = some v → table k = v)
    (shakeHit : ∀ k v, shake k = some v → bits k = v) :
    evalVerifierReads table bits (singleDeviceMode1Reader base width pairing bp2 req p pk nonce wire) =
      some (canonicalAcceptedView (bbsEphDevicePort registration.native) out out.bbs.statement.domain
        (registration.native.layout.layout.indexes ∘ registration.native.layout.layout.position)) := by
  apply singleDeviceMode1Reader_eval base width pairing bp2 req table bits p pk nonce wire env registration out rebuilt _ parsed
  exact verifySingleDeviceWire_eval_of_checks base width pairing bp2 p _ nonce env wire table bits shape mode
    registration out parsed domain c inner reply (fixtureReads_agree sha shake table bits shaHit shakeHit _ _ read)
    domainEq challengeEq bbs eph

end DeviceBinding.AnonymousEnrollment.Search
