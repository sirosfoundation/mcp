-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import RegisteredStagedEvidenceAuthentication
import PublicFieldConstructor

/-! Reduce the outer record correspondence to the literal source constructor
and local fields on the finite cache reached by the original reader. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily
namespace FixedSchemaRawSetup

open OracleComp OracleSpec SharedShaXmd ShakeFork Socket AcceptedTranscript
open RegisteredCurves RegisteredCurves.CommonEvidence

set_option maxRecDepth 10000
set_option maxHeartbeats 2600000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {setup : SchemaRegistrationInput base template}
variable {State Nonce GT : Type}
variable [AddCommGroup GT] [Module BLSScalar GT]


variable (fixed : FixedSchemaRawSetup setup Nonce GT)
variable (attrs : List RegisteredSourceDeviceAttribute)


open PublicFields
/-- The remaining source computations receive only the callback's finite
tables, public request and wire. A failure carries no components. -/
abbrev PublicReader :=
  AnnexPresentationRequest → ByteArray → VerifierReadAlists →
    Option (Result × (Staged.Port → List Octets))

def emitPublic (base : BbsEphRequest limbs coreCount L) (reader : PublicReader) : OrdinaryEmitter :=
  fun req input cache =>
    match reader req input cache with
    | none => .symbol ":invalid"
    | some (r,keys) =>
      emit input req.nonce req.context base.layout.credentialIndex base.layout.pluginIndex
        (Staged.retain cache keys) (some r)

variable [DecidableEq GT] (issuer : BlsG2)
variable (binding : (fixed.family 0 0).OriginalSourceBinding
  (profile := profile) [registeredSourceCredentialConfig base]
  (primitives base fixed.pairing fixed.bp2 issuer))
variable (reader : PublicReader) (bls : Value → Option BlsG1) (encode : Value → Value)

/-- No portable alist, target reader, successful export or projection is supplied.
Interpret just the reached local components, their bytes and the source support. -/
def LocalReading :=
  ∀ d a (n : Nonce) (sha : ByteArray → BindingDigest) (xof : ByteArray → Prefix128)
    (input : ByteArray),
    sha setup.address = d →
    a = bbsScalarView (toFieldWord (fixedExpand sha
      (bytes (configuredDomainPayload (setup.withDigest d).requestBase)) issuerDomainTag)) →
    let run := fixed.registeredStagedProgram attrs (emitPublic base reader) d a n input
    let req := (setup.withDigest d).request.atNonce (fixed.nonce n)
    let raw := stagedWire base input sha xof
    ∀ r keys, reader req input (run.fixedAcquire sha xof) = some (r,keys) →
    ∃ c : Components bls (fixed.sourceBinding binding d a) n raw sha xof r.target,
      keys = Staged.support sha xof run ∧ c.selection.rows.envelope = r.envelope ∧
      c.bbs.component = wire encode r.bbs r.eph ∧ c.eph.component = r.eph

noncomputable def ordinary_of_local
    (facts : fixed.LocalReading attrs issuer binding reader bls encode) :
    fixed.OrdinaryRepresentation attrs (emitPublic base reader) issuer binding bls (portable encode) := by
  classical
  intro d a n sha xof input hit domain
  let run := fixed.registeredStagedProgram attrs (emitPublic base reader) d a n input
  let req := (setup.withDigest d).request.atNonce (fixed.nonce n)
  let raw := stagedWire base input sha xof
  let cache := run.fixedAcquire sha xof
  let b := fixed.sourceBinding binding d a
  change Staged.Image bls (portable encode) b n raw sha xof run (emitPublic base reader req input cache)
  unfold emitPublic
  cases h : reader req input cache with
  | none => exact .invalid rfl
  | some pair =>
    rcases pair with ⟨r, keys⟩
    have parts := facts d a n sha xof input hit domain r keys h
    let c := Classical.choose parts
    have holds := Classical.choose_spec parts
    have same : keys = Staged.support sha xof run := holds.1
    rw [same]
    let record := emit input req.nonce req.context base.layout.credentialIndex
      base.layout.pluginIndex (Staged.joint sha xof run) (some r)
    let o : Staged.Ordinary (fixed.family d a) n raw sha xof run record :=
      ⟨r.target, r.envelope, r.eph, rfl, rfl, rfl, rfl, rfl,
        congrArg (fun v => some (Acl2ExportValue.integer (.ofNat v)))
          (((fixed.family d a).registration.atNonce (fixed.nonce n)).credential.symm),
        rfl, rfl, rfl, rfl⟩
    have built : buildFullEnvelope _ _ _ raw.1 raw.2 = some o.envelope :=
      c.selection.rows.build.2.trans (congrArg some holds.2.1)
    have sel := selection_unique c.selection
      (Classical.choice (selection_of_build (fixed.family d a) n b.scope (raw := raw) built))
    refine Staged.Image.fields o ?_
    have project :
        ∀ s : (fixed.family d a).OriginalSourceSelection [registeredSourceCredentialConfig base] n raw,
          c.selection = s →
          ∃ bc : BbsFacts b s sha, bc.component = portable encode record ∧
            ∃ ec : EphFacts bls bc xof, ec.component = o.eph ∧ ec.fields.val.message = o.target := by
      intro s sameSel
      subst s
      exact ⟨c.bbs, holds.2.2.1, c.eph, holds.2.2.2, c.target⟩
    let q := project _ sel
    let bc := Classical.choose q
    let ec := Classical.choose (Classical.choose_spec q).2
    have eh := Classical.choose_spec (Classical.choose_spec q).2
    exact ⟨built, bc, (Classical.choose_spec q).1, ec, eh.1,
      ec.messageBytes.trans (congrArg some eh.2)⟩

variable [SampleableType Nonce]

theorem provisioned_registered_local_field_authentication
    (facts : fixed.LocalReading attrs issuer binding reader bls encode)
    (pad : Fin 2 → ByteArray) (valid : base.transfer.Valid)
    (bitsMatch : base.layout.deviceAttribute.bits = base.transfer.bx)
    (paramsMatch : base.layout.params = deviceParamsBytes profile base.transfer)
    (pre : ∀ d a, (fixed.family d a).issuerModel.PK → P256Point →
      OracleComp (unifSpec + SignSpec BLSScalar BlsG1 L) State)
    (wallet : BindingDigest → State → Nonce → P256Point → OracleComp Client ByteArray) (fallback : ByteArray)
    (qH qG s : Nat)
    (signBudget : ∀ d (k : EnrollmentSecret) st n, IsQueryBoundP (wallet d st n (k.val • p256Generator))
      (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ d (k : EnrollmentSecret) st n, PFunctor.FreeM.IsChargeBound (wallet d st n (k.val • p256Generator))
      clientShaCharge qH)
    (shakeBudget : ∀ d (k : EnrollmentSecret) st n, IsQueryBoundP (wallet d st n (k.val • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) :
    schemaPublicRawAuthenticationBound (profile := profile) setup fixed.family pad valid bitsMatch paramsMatch
      [registeredSourceCredentialConfig base]
      (fun d a _ n raw => (fixed.registeredStagedProgram attrs (emitPublic base reader) d a n raw).readTarget DecodedOriginalExport.target)
      pre wallet fallback qH qG s ht hx T U hb V :=
  fixed.provisioned_registered_ordinary_evidence_authentication attrs (emitPublic base reader)
    issuer binding (fixed.ordinary_of_local attrs issuer binding reader bls encode facts)
    pad valid bitsMatch paramsMatch pre wallet fallback qH qG s signBudget shaBudget shakeBudget ht hx T U hb V

end FixedSchemaRawSetup
end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily
