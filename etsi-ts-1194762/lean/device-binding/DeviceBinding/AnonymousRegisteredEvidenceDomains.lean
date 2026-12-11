-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredKeyedDomains
import DeviceBinding.AnonymousRegisteredEvidencePrefix
import DeviceBinding.AnonymousRegisteredRecoveryGame

namespace DeviceBinding.AnonymousEnrollment.Search
open Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning
open OracleComp OracleSpec AcceptedTranscript Rewinding

variable {L limbs N honest controlled : Nat} {State Nonce : Type}
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (schema : Schema L base.transfer.bx limbs) (p : Profile)
variable (ctx : PublicPrefix schema I.PK BlsG1 State honest controlled)
variable (nonce : Nonce) (reads : List PrefixHashRead)
local notation "Row" => LayoutRow base × WalletLog honest
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled

/-- Encoding the nonce leaves the original issuer domain and issuance list intact. -/
theorem registeredEvidence_byteOriginal_domains (encode : Nonce → ByteArray)
    (rows : List Row) (e : E) (k : I.K)
    (evidenceEq : registeredEvidence base I schema p ctx nonce reads rows = some e)
    (domain : ctx.domain = I.dom (I.pk k))
    (domains : ∀ row ∈ ctx.issued, row.record.domain = I.dom (I.pk k)) :
    (byteOriginal encode e.original).issuerDomain = I.dom (I.pk k) ∧
      ∀ row ∈ (byteOriginal encode e.original).issued,
        row.record.domain = (byteOriginal encode e.original).issuerDomain := by
  unfold registeredEvidence at evidenceEq
  cases h : rows.getLast? with
  | none => simp [h] at evidenceEq
  | some original =>
    simp [h] at evidenceEq
    cases evidenceEq
    constructor
    · exact domain
    · intro row mem
      exact (domains row mem).trans domain.symm

variable [SampleableType Nonce]
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
local notation "KCaptured" => Option ((I.K × PublicPrefix schema I.PK BlsG1 State honest controlled) × Nonce) × List PrefixHashRead
local notation "KStage" => (KCaptured × LocalShakeCache) × Logs honest

/-- The exact reached keyed prefix transfers its sampled issuer domain to the returned byte original. -/
theorem registeredKeyedEvidence_byteOriginal_domains
    (keys : Fin honest → EnrollmentSecret) (st : KStage × Cache)
    (seen : st ∈ support (runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys)
      (fun _ => none)))
    (k : I.K)
    (prepared : st.1.1.1.1 = some ((k,ctx),nonce))
    (rows : List Row) (e : E) (encode : Nonce → ByteArray)
    (evidenceEq : registeredEvidence base I schema p ctx nonce reads rows = some e) :
    (byteOriginal encode e.original).issuerDomain = I.dom (I.pk k) ∧
      ∀ row ∈ (byteOriginal encode e.original).issued,
        row.record.domain = (byteOriginal encode e.original).issuerDomain := by
  obtain ⟨domain,domains⟩ := registeredSearchSetupRawKeyed_domains base I schema choose pre
    keys st seen k ctx nonce prepared
  exact registeredEvidence_byteOriginal_domains base I schema p ctx nonce reads encode
    rows e k evidenceEq domain domains

end DeviceBinding.AnonymousEnrollment.Search
