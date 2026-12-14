-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredFinalAccountability
import CommonEvidenceReplay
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
variable {honest : Nat}
variable (req : Profile → family.issuerModel.PK → ByteArray → AnnexPresentationRequest)
variable (read : Profile → family.issuerModel.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option ByteArray))
local notation "full" => fullEnvelope base configs plan read
local notation "Row" => LayoutRow base × WalletLog honest
open RegisteredCurves


private theorem evalBind {X Y : Type} (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128)
    (prog : OracleComp VerifierReads X) (next : X → OracleComp VerifierReads Y) :
    evalVerifierReads table sh (prog >>= next) = evalVerifierReads table sh (next (evalVerifierReads table sh prog)) := by
  simp only [evalVerifierReads,simulateQ_bind]
  rfl

/-- Recover the message actually returned by the full reader before the
disclosure rows were built. No source witness, attribution or agreement
of signing logs is needed for this implication. -/
theorem anonymousOriginal_readTarget
    (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (o : Row)
    (facts : OriginalRowReads base I VR PT req full p pk (family.nonceBytes n) table sh o)
    (accepted : o.1.original.accepted.isSome) :
    ∃ msg, evalVerifierReads table sh (read p pk (family.nonceBytes n) o.1.original.wire) = some msg := by
  let nonce := family.nonceBytes n
  let wire := o.1.original.wire
  have kept := accepted
  rw [facts.original] at kept
  simp only [retainedReadAt, Option.isSome_map] at kept
  have parsed := (parsedReadback_isSome base I VR PT req full p pk nonce wire table sh).trans kept
  obtain ⟨observed,native⟩ := Option.isSome_iff_exists.mp parsed
  obtain ⟨e,_,_,fullRead,_,_⟩ := selectedReadback base I VR PT req full p pk nonce sh table wire observed native
  change evalVerifierReads table sh (fullEnvelope base configs plan read p pk nonce wire) = some e at fullRead
  unfold fullEnvelope at fullRead
  rw [evalBind] at fullRead
  cases hit : evalVerifierReads table sh (read p pk nonce wire) with
  | none => rw [hit] at fullRead; cases fullRead
  | some msg => exact ⟨msg,rfl⟩

/-- A common record at the actual original wire gives the matching
source and the retained-alist replay. It is independent of which
enrollment the recovery later returns. -/
theorem anonymousOriginal_checkedSource
    (binding : family.OriginalSourceBinding (profile := p) configs
      (primitives base family.pairing family.bp2 base.issuer))
    (bls : CommonEvidence.Value → Option BlsG1)
    (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (o : Row)
    (facts : OriginalRowReads base I VR PT req full p pk (family.nonceBytes n) table sh o)
    (accepted : o.1.original.accepted.isSome)
    (input : CommonEvidence.Input)
    (checked : ∀ msg, evalVerifierReads table sh (read p pk (family.nonceBytes n) o.1.original.wire) = some msg →
      CommonEvidence.check bls binding pk n
        (o.1.original.wire,publishedRowsAt plan table sh o.1.original.wire) table sh
        (read p pk (family.nonceBytes n) o.1.original.wire) input = some msg) :
    ∃ msg, evalVerifierReads table sh (read p pk (family.nonceBytes n) o.1.original.wire) = some msg ∧
      input.record.readOriginalTarget = some msg ∧
      (∃ joint, input.tables = some joint ∧
        replayVerifierReadAlists joint (read p pk (family.nonceBytes n) o.1.original.wire) = some (some msg)) ∧
      Nonempty (OriginalAcceptedSource binding pk n
        (o.1.original.wire,publishedRowsAt plan table sh o.1.original.wire) table sh msg) := by
  obtain ⟨msg,hit⟩ := anonymousOriginal_readTarget family issuer point other plugins ok
    p n pk configs plan req read table sh o facts accepted
  obtain ⟨source, ⟨joint, cells, replay⟩, projected⟩ := CommonEvidence.check_source (checked msg hit)
  rw [hit] at replay
  exact ⟨msg,hit,source,⟨joint,cells,replay⟩,projected⟩

end DeviceBinding.AnonymousEnrollment.Search.Runtime
