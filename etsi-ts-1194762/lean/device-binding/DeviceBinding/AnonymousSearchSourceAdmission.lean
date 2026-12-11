-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchDecoratedAdmission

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

/-- After full-source acceptance, construct the physical envelope using
this presentation's public disclosure queries in their registered order. -/
noncomputable def fullEnvelope {PK : Type} (base : BbsEphRequest limbs N L)
    (configs : List FullEnvelopeCredentialConfig) (plan : ByteArray → List (List ByteArray))
    (read : Profile → PK → ByteArray → ByteArray → OracleComp VerifierReads (Option ByteArray))
    (p : Profile) (pk : PK) (nonce wire : ByteArray) : OracleComp VerifierReads (Option Octets) := do
  match ← read p pk nonce wire with
  | none => pure none
  | some _ => readAfterDisclosurePublication plan Prod.mk (fun w => pure (originalSourceEnvelope base configs w)) wire

/-- A projected accepted source on the original raw bytes implies native
admission with the identity veto. No replay sibling or recovery is assumed. -/
theorem fullSourceAdmission (binding : family.OriginalSourceBinding (profile := p) configs fixed)
    (req : Profile → family.issuerModel.PK → ByteArray → AnnexPresentationRequest)
    (read : Profile → family.issuerModel.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option ByteArray))
    (valid : base.transfer.Valid) (domain : Nat)
    (installed : base.hashToScalar bbsDomainDst (configuredDomainPayload base) = some (domain : BLSScalar))
    (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (wire target : ByteArray)
    (setupWord : domain = bbsScalarView (toFieldWord (fixedExpand table (bytes (configuredDomainPayload base)) issuerDomainTag)))
    (request : req p pk (family.nonceBytes n) = template.atNonce (family.nonce n))
    (hit : evalVerifierReads table sh (read p pk (family.nonceBytes n) wire) = some target)
    (source : Nonempty (OriginalAcceptedSource binding pk n (wire,publishedRowsAt plan table sh wire) table sh target))
    (rows : ∀ rd : DecoratedBbsEphRead (family.registration.atNonce (family.nonce n)).native
        (configs.map (·.disclosedIndexes)) (supplyEnvelope (originalSourceEnvelope base configs) (wire,publishedRowsAt plan table sh wire)),
        SelectedDisclosureRows rd.output base.disclosures) :
    ∃ a, evalVerifierReads table sh (parsedReadback base req (fullEnvelope base configs plan read) I VR PT p pk (family.nonceBytes n) wire) = some a ∧
      innerMessage base.pedersen VR a.output = target ∧
      nativeSearchCheck base I VR p (fun _ => true) tomGT tomHT valid a = true := by
  let raw : DecoratedWire := (wire,publishedRowsAt plan table sh wire)
  let env := originalSourceEnvelope base configs
  let positions := configs.map (·.disclosedIndexes)
  let w := family.decoratedWireVerifier env positions n
  let old := fixedObservation (profile := p) base.pedersen w table sh (family.decoratedWireParsed env positions n) raw
  obtain ⟨projection⟩ := source
  obtain ⟨ready⟩ := projection.prepared valid domain installed setupWord
  have reached := ready.reads_target
  rw [family.concreteDecoratedWireRead_eval] at reached
  change (if family.decoratedWireChecks (profile := p) w valid base.layout.deviceAttribute.bits (family.nonceBytes n) pk old [] then
    some (innerMessage base.pedersen w raw) else none) = some target at reached
  have score : family.decoratedWireChecks (profile := p) w valid base.layout.deviceAttribute.bits (family.nonceBytes n) pk old [] = true := by
    by_contra neg
    rw [show family.decoratedWireChecks (profile := p) w valid base.layout.deviceAttribute.bits (family.nonceBytes n) pk old [] = false from
      Bool.eq_false_iff.mpr neg] at reached
    cases reached
  rw [score] at reached
  have targetEq : innerMessage base.pedersen w raw = target := Option.some.inj reached
  let rd := ready.retained
  let reg := family.registration.atNonce (family.nonce n)
  let out : SelectedOutput base := ⟨family.nonceBytes n,recheckDisclosures rd.output base.disclosures (rows rd)⟩
  let a := fixedObservation (profile := p) base.pedersen VR table sh PT out
  obtain ⟨dispatch,msg,bbs,eph⟩ := decoratedAdmission family issuer point other plugins ok p env positions n raw table sh
    valid base.layout.deviceAttribute.bits pk rd (rows rd) score
  have supplied : evalVerifierReads table sh (fullEnvelope base configs plan read p pk (family.nonceBytes n) wire) =
      some (supplyEnvelope env raw).1.envelope := by
    unfold fullEnvelope
    rw [evalBind,hit]
    change evalVerifierReads table sh (readAfterDisclosurePublication plan Prod.mk (fun w => pure (env w)) wire) = _
    rw [evalReadAfterDisclosurePublication]
    have built : (env raw).isSome := ready.builtEnvelope
    change env raw = some ((env raw).getD [])
    cases e : env raw with
    | none => rw [e] at built; contradiction
    | some e => rfl
  refine ⟨a,?_,msg.trans targetEq,?_⟩
  · unfold parsedReadback
    rw [evalBind,supplied]
    dsimp only
    rw [request,dispatch]
    exact registeredVerifierReads_eval (profile := p) base.pedersen VR PT out table sh
  · have width : 16 ≤ a.output.1.size := reg.native_bounds.2.2.1
    simp only [nativeSearchCheck, Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨True.intro,bbs⟩,eph⟩,width⟩

end DeviceBinding.AnonymousEnrollment.Search.Runtime
