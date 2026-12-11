-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchSourceAdmission
import DeviceBinding.AnonymousSearchOriginalDisclosures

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

private theorem evalBind {X Y : Type} (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128)
    (prog : OracleComp VerifierReads X) (next : X → OracleComp VerifierReads Y) :
    evalVerifierReads table sh (prog >>= next) = evalVerifierReads table sh (next (evalVerifierReads table sh prog)) := by
  simp only [evalVerifierReads,simulateQ_bind]
  rfl

private theorem sameNonceRows {L limbs N : Nat} {base : BbsEphRequest limbs N L}
    {a b : ByteArray} (sameNonce : a = b) (mapped : DisclosureScalarMap L)
    (source : BbsEphOutput {base with nonce := b,disclosures := mapped}) (physical : BbsEphOutput {base with nonce := a})
    (sameEnv : source.envelope = physical.envelope) (sameWire : source.presentation = physical.presentation) :
    SelectedDisclosureRows source base.disclosures := by
  subst b
  exact selectedRows_of_same_wire (base := {base with nonce := a}) mapped source physical sameEnv sameWire

/-- On a retained original, successful physical parsing itself establishes
the finite callback agreement. The only semantic input is the full-source
projection at the reached tables, wire and target. -/
theorem retainedSourceAdmission (binding : family.OriginalSourceBinding (profile := p) configs fixed)
    (req : Profile → family.issuerModel.PK → ByteArray → AnnexPresentationRequest)
    (read : Profile → family.issuerModel.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option ByteArray))
    (valid : base.transfer.Valid) (domain : Nat)
    (installed : base.hashToScalar bbsDomainDst (configuredDomainPayload base) = some (domain : BLSScalar))
    (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (wire : ByteArray)
    (setupWord : domain = bbsScalarView (toFieldWord (fixedExpand table (bytes (configuredDomainPayload base)) issuerDomainTag)))
    (request : req p pk (family.nonceBytes n) = template.atNonce (family.nonce n))
    (projects : ∀ msg, evalVerifierReads table sh (read p pk (family.nonceBytes n) wire) = some msg →
      Nonempty (OriginalAcceptedSource binding pk n (wire,publishedRowsAt plan table sh wire) table sh msg))
    (retained : (evalVerifierReads table sh (registeredMode1Reader base req (fullEnvelope base configs plan read) p pk (family.nonceBytes n) wire)).isSome) :
    ∃ a msg, evalVerifierReads table sh (read p pk (family.nonceBytes n) wire) = some msg ∧
      evalVerifierReads table sh (parsedReadback base req (fullEnvelope base configs plan read) I VR PT p pk (family.nonceBytes n) wire) = some a ∧
      innerMessage base.pedersen VR a.output = msg ∧ nativeSearchCheck base I VR p (fun _ => true) tomGT tomHT valid a = true := by
  let nonce := family.nonceBytes n
  let raw : DecoratedWire := (wire,publishedRowsAt plan table sh wire)
  let env := originalSourceEnvelope base configs
  let full := fullEnvelope base configs plan read
  have parsed := (parsedReadback_isSome base I VR PT req full p pk nonce wire table sh).trans retained
  obtain ⟨observed,native⟩ := Option.isSome_iff_exists.mp parsed
  obtain ⟨e,reg,out,fullRead,dispatch,_⟩ := selectedReadback base I VR PT req full p pk nonce sh table wire observed native
  change evalVerifierReads table sh (fullEnvelope base configs plan read p pk nonce wire) = some e at fullRead
  unfold fullEnvelope at fullRead
  rw [evalBind] at fullRead
  cases readTarget : evalVerifierReads table sh (read p pk nonce wire) with
  | none => rw [readTarget] at fullRead; cases fullRead
  | some msg =>
    rw [readTarget] at fullRead
    change evalVerifierReads table sh (readAfterDisclosurePublication plan Prod.mk (fun w => pure (env w)) wire) = some e at fullRead
    rw [evalReadAfterDisclosurePublication] at fullRead
    change env raw = some e at fullRead
    have sameEnv : (supplyEnvelope env raw).1.envelope = e := by
      change (env raw).getD [] = e
      rw [fullRead]
      rfl
    have physical := dispatchBytes dispatch
    have reqEq : req p pk nonce = template.atNonce (family.nonce n) := request
    have nonceEq : (req p pk nonce).nonce = family.nonceBytes n := congrArg AnnexPresentationRequest.nonce reqEq
    have mapped : ∀ rd : DecoratedBbsEphRead (family.registration.atNonce (family.nonce n)).native
        (configs.map (·.disclosedIndexes)) (supplyEnvelope env raw), SelectedDisclosureRows rd.output base.disclosures := by
      intro rd
      obtain ⟨oe,ow,_⟩ := rd.original_bytes_and_disclosures
      exact sameNonceRows (base := base) nonceEq _ rd.output out (oe.trans (sameEnv.trans physical.1.symm)) (ow.trans physical.2.symm)
    obtain ⟨a,actual,atTarget,ok⟩ := fullSourceAdmission family issuer point other plugins ok p n pk configs plan binding req read valid domain installed
      table sh wire msg setupWord request readTarget (projects msg readTarget) mapped
    exact ⟨a,msg,rfl,actual,atTarget,ok⟩

end DeviceBinding.AnonymousEnrollment.Search.Runtime
