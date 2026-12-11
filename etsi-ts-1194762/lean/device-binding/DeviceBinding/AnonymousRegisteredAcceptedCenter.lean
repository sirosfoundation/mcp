-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchRetainedAdmission
import DeviceBinding.AnonymousSearchPublicAdmission
import DeviceBinding.AnonymousPhysicalSearchLoss

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open ConfiguredRawFamily
set_option quotPrecheck false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {L limbs N : Nat} {base : BbsEphRequest limbs N L} {template : AnnexPresentationRequest}
variable {Nonce K GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (family : ConfiguredRawFamily base template Nonce K GT)
variable (issuer : ConfiguredBbsPublicKey (base.issuerSetup family.bp2)) (point : issuer.point = base.issuer)
variable (other : Fin 2 → ScalarVerifierPort (SelectedOutput base))
variable (plugins : (i : Fin 2) → ScalarPluginPort (other i) base.pedersen)
variable (ok : SelectedOutput base → Bool)
local notation "I" => family.issuerModel
local notation "VR" => verifier base family.pairing family.bp2 family.keyGen family.key family.sign issuer point family.nondegenerate other plugins ok
local notation "PT" => parsedTail base family.pairing family.bp2 family.keyGen family.key family.sign issuer point family.nondegenerate other plugins ok
variable (p : Profile) (n : Nonce) (pk : family.issuerModel.PK)
variable (configs : List FullEnvelopeCredentialConfig)
variable (plan : ByteArray → List (List ByteArray))
variable {Bls Tom E2 SourceGT : Type}
variable {fixed : OriginalSourceInterpretation Bls Tom E2 SourceGT GT L}

variable {honest : Nat}

/-- An accepted original supplies an admitted center for its actual physical row.
The three row identities are exactly the projections of `familyWires`. -/
theorem retainedOriginal_isSearchCenter (binding : family.OriginalSourceBinding (profile := p) configs fixed)
    (req : Profile → family.issuerModel.PK → ByteArray → AnnexPresentationRequest)
    (read : Profile → family.issuerModel.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option ByteArray))
    (valid : base.transfer.Valid) (domain : Nat)
    (installed : base.hashToScalar bbsDomainDst (configuredDomainPayload base) = some (domain : BLSScalar))
    (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (row : LayoutRow base × WalletLog honest)
    (setupWord : domain = bbsScalarView (toFieldWord (fixedExpand table (bytes (configuredDomainPayload base)) issuerDomainTag)))
    (request : req p pk (family.nonceBytes n) = template.atNonce (family.nonce n))
    (projects : ∀ msg, evalVerifierReads table sh (read p pk (family.nonceBytes n) row.1.original.wire) = some msg →
      Nonempty (OriginalAcceptedSource binding pk n (row.1.original.wire,publishedRowsAt plan table sh row.1.original.wire) table sh msg))
    (originalRead : row.1.original.accepted = retainedReadAt
      (encodedRegisteredReader base I (fun x : ByteArray => x) req (fullEnvelope base configs plan read))
      table sh p pk (family.nonceBytes n) row.1.original.wire)
    (parsedRead : row.1.parsed = evalVerifierReads table sh (parsedReadback base req
      (fullEnvelope base configs plan read) I VR PT p pk (family.nonceBytes n) row.1.original.wire))
    (forkRead : row.1.forkCenter = row.1.parsed.map fun b => ⟨b.binding,table (bbsB0Address base.pedersen VR b)⟩)
    (accepted : row.1.original.accepted.isSome) :
    ∃ c a, rowCenter base row = some c ∧ row.1.parsed = some a ∧
      publicAdmission base family.pairing family.bp2 p valid a = true := by
  have kept := accepted
  rw [originalRead] at kept
  simp only [retainedReadAt,Option.isSome_map] at kept
  obtain ⟨a,_,_,hp,_,admit⟩ := retainedSourceAdmission family issuer point other plugins ok p n pk configs plan
    binding req read valid domain installed table sh row.1.original.wire setupWord request projects kept
  have hp' := parsedRead.trans hp
  rw [publicAdmission_eq] at admit
  refine ⟨⟨a.binding,table (bbsB0Address base.pedersen VR a)⟩,a,?_,hp',admit⟩
  obtain ⟨orig,ho⟩ := Option.isSome_iff_exists.mp accepted
  simp [rowCenter,ho,forkRead,hp']

end DeviceBinding.AnonymousEnrollment.Search.Runtime
