-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerJointSampling
import DeviceBinding.RegisteredSchemaRequest

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open ConfiguredRawFamily RegisteredCurves CommonEvidence
open SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
open Signing.ReplayAuxiliary (baseCost)
open scoped Classical

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
variable {L limbs N : Nat} {base : BbsEphRequest limbs N L}

namespace JointRegistration


variable {honest controlled : Nat} {Nonce State : Type}
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]

/-- Public registration and secret generation are fixed independently of the
answers. The credential template is single-credential, with its naming digest
to be filled from the public oracle. Device positions are ordered. -/
structure Deployment (root : BbsEphRequest limbs N L) (Nonce GT : Type)
    [AddCommGroup GT] [Module BLSScalar GT] where
  template : AnnexPresentationRequest
  cred : AnnexCredentialRequest
  single : template.credentials = [cred]
  reg : AnnexRequestRegistration root template
  schema : Schema L root.transfer.bx limbs
  indexes : root.layout.layout.limbsSignedIndex = schema.deviceIndex
  bp2 : BlsG2
  issuerValid : root.issuer.val ≠ 0
  issuerWire : octets (encodeBlsG2Point root.issuer.val) = root.scope.issuerKey
  draw : ProbComp (IssuerReceipt.Scalar root bp2)
  exponent : IssuerReceipt.Exponent L
  pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT
  nd : ∀ a : BlsG1, pairing a bp2 = 0 → a = 0
  valid : root.transfer.Valid
  encode : Nonce → AnnexVerifierNonce
  injective : Function.Injective encode

variable {root : BbsEphRequest limbs N L}
variable (d : Deployment root Nonce GT) (t : Parameters)
namespace Deployment

def request := d.template.withSingleSchemaDigest d.cred t.schemaBytes
def spec := (requestWithProvisionedDomain root t.domain.val).forRequestContext (d.request t)

def registration : AnnexRequestRegistration (d.spec t) (d.request t) :=
  let r := d.reg.withSingleSchemaDigest d.cred d.single t.schemaBytes t.width
  ⟨r.entry,r.widths,r.entryAt,r.deviceId,r.credential,r.attributeMatches,r.params,
    r.context,r.pluginIds,r.disclosureCounts,r.issuer⟩

theorem domain :
    (d.spec t).hashToScalar bbsDomainDst (configuredDomainPayload (d.spec t)) =
      some t.domain := by
  have eq := requestWithProvisionedDomain_hash root t.domain.val
  rw [ZMod.natCast_zmod_val] at eq
  exact eq

def publicAt : ConfiguredBbsPublicKey ((d.spec t).issuerSetup d.bp2) :=
  ⟨root.issuer,d.issuerValid,t.domain,by
    change (d.spec t).hashToScalar bbsDomainDst (bbsDomainPayload
      (octets (encodeBlsG2Point root.issuer.val)) (frameCredentialHeader L root.scope.issuerSchema)
      root.generators) = _
    rw [d.issuerWire]
    exact d.domain t⟩

def key (x : IssuerReceipt.Scalar root d.bp2) :
    ConfiguredBbsSigningKey ((d.spec t).issuerSetup d.bp2) :=
  ⟨x.x,x.valid,t.domain,by
    change (d.spec t).hashToScalar bbsDomainDst (bbsDomainPayload
      (octets (encodeBlsG2Point (x.x • d.bp2 : BlsG2).val)) (frameCredentialHeader L root.scope.issuerSchema)
      root.generators) = _
    rw [x.wire]
    exact d.domain t⟩

theorem key_public (x : IssuerReceipt.Scalar root d.bp2) :
    (d.key t x).publicKey = d.publicAt t := by
  have r := (d.key t x).publicKey.read_wire
  have p := (d.publicAt t).read_wire
  rw [show (d.key t x).publicKey.wire = root.scope.issuerKey from x.wire] at r
  rw [show (d.publicAt t).wire = root.scope.issuerKey from d.issuerWire] at p
  exact ConfiguredBbsPublicKey.eq_iff_point.mpr (Option.some.inj (r.symm.trans p))

noncomputable def sign (x : IssuerReceipt.Scalar root d.bp2) (m : Fin L → BLSScalar) :=
  checkedBbsSign root.generators t.domain x.x (d.exponent x.x t.domain m) m

noncomputable def issuer : Issuer BLSScalar BlsG1 L :=
  ((d.spec t).issuerSetup d.bp2).issuerModel d.draw (d.key t) (d.sign t)

theorem installed (x : IssuerReceipt.Scalar root d.bp2) :
    ((d.spec t).issuerSetup d.bp2).provisionKey x.x = some (d.key t x) ∧
    (d.issuer t).pk x = d.publicAt t ∧ (d.issuer t).dom ((d.issuer t).pk x) = t.domain ∧
    ((d.key t x).publicKey.wire = root.scope.issuerKey) := by
  exact ⟨BbsIssuerSetup.provisionKey_of_domain _ _ x.valid (d.key t x).domainRead,d.key_public t x,rfl,x.wire⟩

theorem request_registration (n : Nonce) :
    registerAnnexRequest (d.spec t) ((d.request t).atNonce (d.encode n)) =
      some ((d.registration t).atNonce (d.encode n)) :=
  ((d.registration t).atNonce (d.encode n)).read

/-- External application and full source reader ports. No device handle,
issuance record, challenge log or enrollment selector is a reader input. -/
structure PortsFor (d : Deployment root Nonce GT) where
  other : (t : Parameters) → Fin 2 → ScalarVerifierPort (SelectedOutput (d.spec t))
  plugins : (t : Parameters) → (i : Fin 2) → ScalarPluginPort (other t i) root.pedersen
  ok : (t : Parameters) → SelectedOutput (d.spec t) → Bool
  configs : List FullEnvelopeCredentialConfig
  plan : ByteArray → List (List ByteArray)
  read : Parameters → Profile → Octets → ByteArray → ByteArray → OracleComp VerifierReads (Option ByteArray)

variable [DecidableEq GT] (ports : PortsFor d) (p : Profile)

noncomputable def session
    (choose : Parameters → (Fin honest → PublicKey) →
      OracleComp MixedPublicReads (Fin controlled → PublicKey))
    (pre : Parameters → (Owner honest controlled → PublicKey) →
      OracleComp (IssueClient honest controlled L BlsG1) State)
    (wallet : Parameters → State → Nonce → OracleComp (WalletClient honest) ByteArray) :
    Session L limbs N honest controlled Nonce State where
  spec := d.spec t
  I := d.issuer t
  v := Runtime.verifier (d.spec t) d.pairing d.bp2 d.draw (d.key t) (d.sign t)
    (d.publicAt t) rfl d.nd (ports.other t) (ports.plugins t) (ports.ok t)
  parsed := Runtime.parsedTail (d.spec t) d.pairing d.bp2 d.draw (d.key t) (d.sign t)
    (d.publicAt t) rfl d.nd (ports.other t) (ports.plugins t) (ports.ok t)
  req := fun _ _ n => {d.request t with nonce := n}
  source := fullEnvelope (d.spec t) ports.configs ports.plan (fun mode pk => ports.read t mode pk.wire)
  schema := d.schema
  choose := choose t
  pre := fun _ => pre t
  wallet := wallet t
  encode := d.encode
  valid := d.valid
  check := publicAdmission (d.spec t) d.pairing d.bp2 p d.valid

end Deployment
end JointRegistration
end DeviceBinding.AnonymousEnrollment.Search.Runtime
