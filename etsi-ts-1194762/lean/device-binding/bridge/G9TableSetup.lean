-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9RawIssuance
import DeviceBinding.G9SchemaReadback
import ProvisionedRetainedSourceRead

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
open Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open SharedShaReplay.ShakeFork ConfiguredRawFamily
open scoped Classical
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 400000
set_option maxRecDepth 8200

/-! Public setup and the actual issuance prefix. The schema name comes from
the first read. The full encoded schema, issuer key bytes and generators
enter the three domain reads. No domain or digest agreement test is used. -/

variable {limbs n L : Nat} {State : Type}

structure Record (L : Nat) (State : Type) where
  schema : BindingDigest
  domain : Nat
  state : State
  signed : Issued L

/-- The signer gets the sampled issuer scalar and the installed domain.
Pre-nonce strategy parameters do not include the secret or future nonce. -/
abbrev Signing (L : Nat) := BLSScalar → BLSScalar → Signer L
abbrev Before (L : Nat) (State : Type) :=
  BindingDigest → BLSScalar → OracleComp (Issuance L) State

variable (base : BbsEphRequest limbs n L) (bp2 : BlsG2)

structure Material where
  scalar : BLSScalar
  nz : (scalar • bp2 : BlsG2).val ≠ 0
  point : scalar • bp2 = base.issuer
  wire : octets (encodeBlsG2Point (scalar • bp2 : BlsG2).val) = base.scope.issuerKey

variable (key : Material base bp2) (pol : RegisteredIssuerPolicy L)
variable (sign : Signing L) (pre : Before L State)

def domainCalls (text : ByteArray) : OracleComp RawSHA Nat := do
  let seed ← RawSHA.query (b0Key text issuerDomainTag)
  let x ← RawSHA.query (blockKey seed.val 1 issuerDomainTag)
  let y ← RawSHA.query (blockKey (seed.val ^^^ x.val) 2 issuerDomainTag)
  pure (bbsScalarView (toFieldWord (output x y)))

theorem domainCalls_exact (text : ByteArray) (H : PublicSHA) :
    run (domainCalls text) H =
      bbsScalarView (toFieldWord (fixedExpand H text issuerDomainTag)) := by
  simp only [domainCalls, execute_bind]
  rfl

theorem domainCalls_cost (text : ByteArray) :
    IsQueryBoundP (domainCalls text) (fun _ => True) 3 := by
  simp [domainCalls,isQueryBoundP_query_bind_iff]

def setup : OracleComp RawSHA (Record L State) := do
  let name ← RawSHA.query (registeredSchemaAddress base.scope.issuerSchema)
  let d ← domainCalls (bytes (configuredDomainPayload base))
  let r ← issueRun pol (sign key.scalar d) (pre name d) []
  pure ⟨name,d,r.1,r.2⟩

local notation "Setup" => setup base bp2 key pol sign pre
local notation "Text" => bytes (configuredDomainPayload base)

theorem setup_exact (H : PublicSHA) :
    let name := H (registeredSchemaAddress base.scope.issuerSchema)
    let d := bbsScalarView (toFieldWord (fixedExpand H Text issuerDomainTag))
    let out := run (issueRun pol (sign key.scalar d) (pre name d) []) H
    run Setup H = ⟨name,d,out.1,out.2⟩ := by
  simp only [setup,execute_bind,domainCalls_exact]
  rfl

theorem setup_signed (H : PublicSHA) :
    let z := run Setup H
    AllSigned pol (sign key.scalar z.domain) H z.signed := by
  rw [setup_exact]
  exact issueRun_signed _ _ _ _ [] (by simp [AllSigned])

theorem setup_budget (h s b : ℕ)
    (raw : ∀ a d, IsQueryBoundP (pre a d) (fun t => t.isLeft = true) h)
    (queries : ∀ a d, IsQueryBoundP (pre a d) (fun t => t.isRight = true) s)
    (signer : ∀ d xs, IsQueryBoundP (sign key.scalar d xs) (fun _ => True) b) :
    IsQueryBoundP Setup (fun _ => True) (4+h+s*b) := by
  rw [show 4+h+s*b = 1+(3+(h+s*b)) by omega]
  unfold setup
  apply isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
  intro name _
  apply isQueryBoundP_bind (domainCalls_cost _)
  intro d _
  rw [bind_pure_comp,isQueryBoundP_map_iff]
  exact issueRun_budget _ _ _ _ h s b (raw _ _) (queries _ _) (signer _)

variable (template : AnnexPresentationRequest) (cred : AnnexCredentialRequest)
variable (z : Record L State)

def requestAt : AnnexPresentationRequest :=
  template.withSingleSchemaDigest cred (octets (be 32 z.schema.val))

def atSetup : BbsEphRequest limbs n L :=
  (requestWithProvisionedDomain base z.domain).forRequestContext (requestAt template cred z)

local notation "At(" x ")" => atSetup base template cred x

theorem request_field :
    ((requestAt template cred z).credentials.head?).map (·.schemaDigest) =
      some (octets (be 32 z.schema.val)) := by
  have field (name : Octets) :
      ((template.withSingleSchemaDigest cred name).credentials.head?).map (·.schemaDigest) =
        some name := rfl
  exact field (octets (be 32 z.schema.val))

theorem setup_domain :
    (At(z)).hashToScalar bbsDomainDst (configuredDomainPayload (At(z))) =
        some (z.domain : BLSScalar) :=
  requestWithProvisionedDomain_hash base z.domain

theorem setup_names (H : PublicSHA) :
    let r := run Setup H
    NamesSchema (requestAt template cred r) base.scope.issuerSchema H ∧
      (At(r)).scope.context = (requestAt template cred r).context ∧
      configuredDomainPayload (At(r)) =
        bbsDomainPayload base.scope.issuerKey (frameCredentialHeader L base.scope.issuerSchema)
          base.generators ∧
      (At(r)).hashToScalar bbsDomainDst (configuredDomainPayload (At(r))) =
        some (bbsScalarView (toFieldWord (fixedExpand H Text issuerDomainTag)) : BLSScalar) := by
  intro r
  refine ⟨?_,rfl,rfl,?_⟩
  · unfold NamesSchema
    rw [request_field]
    have name : r.schema = H (registeredSchemaAddress base.scope.issuerSchema) :=
      congrArg Record.schema (setup_exact base bp2 key pol sign pre H)
    rw [name]
    rfl
  · rw [setup_domain]
    have d : r.domain = bbsScalarView (toFieldWord (fixedExpand H Text issuerDomainTag)) :=
      congrArg Record.domain (setup_exact base bp2 key pol sign pre H)
    rw [d]

def installed : ConfiguredBbsSigningKey ((At(z)).issuerSetup bp2) where
  scalar := key.scalar
  nonidentity := key.nz
  domain := z.domain
  domainRead := by
    change (requestWithProvisionedDomain base z.domain).hashToScalar bbsDomainDst
      (bbsDomainPayload (octets (encodeBlsG2Point (key.scalar • bp2 : BlsG2).val))
        (frameCredentialHeader L base.scope.issuerSchema) base.generators) = _
    rw [key.wire]
    exact requestWithProvisionedDomain_hash base _

theorem installation :
    let k := installed base bp2 key template cred z
    ((At(z)).issuerSetup bp2).provisionKey key.scalar = some k ∧
      k.publicKey.point = base.issuer ∧ k.publicKey.wire = base.scope.issuerKey ∧
      k.domain = (z.domain : BLSScalar) := by
  exact ⟨BbsIssuerSetup.provisionKey_of_domain _ _ key.nz
    (installed base bp2 key template cred z).domainRead,key.point,key.wire,rfl⟩

/-- The selected request still registers after installing the actual name
and domain. This uses a structurally registered request template only. -/
theorem setup_registers (reg : AnnexRequestRegistration base template)
    (single : template.credentials = [cred]) :
    ∃ r, registerAnnexRequest (At(z)) (requestAt template cred z) = some r := by
  let before : AnnexRequestRegistration (requestWithProvisionedDomain base z.domain) template :=
    ⟨reg.entry,reg.widths,reg.entryAt,reg.deviceId,reg.credential,reg.attributeMatches,reg.params,
      reg.context,reg.pluginIds,reg.disclosureCounts,reg.issuer⟩
  have len : (octets (be 32 z.schema.val)).length = 32 := by
    simp [octets,be_size]
  exact ⟨_,registerAnnexRequest_singleSchemaDigest before cred single _ len⟩

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
