-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousHonestWalletEnvelope
import HonestFourLiveRead
import HonestFourPhysicalReturns
import DeviceBinding.G2FourAccept
import AnonymousIssuerDeploymentAccountability
import DeviceBinding.G9PhysicalReadback

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime.HonestSource
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon ConfiguredRawFamily
open AcceptedTranscript.G9 AcceptedTranscript.G9.PhysicalWire AcceptedTranscript.G2
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
variable {limbs coreCount L k : Nat} (base : BbsEphRequest limbs coreCount L)
variable (date : DateRangePortConfig coreCount) (pm : PolynomialPseudonymPortConfig coreCount k)

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable {profile : Profile}
local notation "MsgHash(" H ")" => (InnerDigestSigning.p256Representative ∘ H)
variable {K : Type} (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
variable (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
variable (issuer : ConfiguredBbsPublicKey (base.issuerSetup bp2)) (point : issuer.point = base.issuer)
variable (nondegenerate : ∀ x : BlsG1, pairing x bp2 = 0 → x = 0)


def planOf (configs : List FullEnvelopeCredentialConfig) (plugins : List Octets) (input : ByteArray) :=
  (fullEnvelopePlan configs plugins input).getD []

variable (fits : base.transfer.bc ≤ 384)
variable (configs : List FullEnvelopeCredentialConfig) (req : ByteArray → AnnexPresentationRequest)
local notation "plan" => planOf configs base.scope.pluginIds
local notation "Go" => liveRead base date pm pairing bp2 keyGen key sign issuer point nondegenerate fits

/-- On the registered issuer and nonce, derive the envelope from the
original wire. No envelope is supplied by the wallet as an oracle input. -/
def source (p : Profile) (pk : Octets) (nonce input : ByteArray) :
    OracleComp VerifierReads (Option ByteArray) := do
  if pk ≠ base.scope.issuerKey ∨ (req nonce).nonce ≠ nonce then return none
  readAfterDisclosurePublication plan Prod.mk (fun w =>
    match originalSourceEnvelope base configs w with
    | none => pure none
    | some env => liveRead (profile := p) base date pm pairing bp2 keyGen key sign issuer point nondegenerate
        fits (req nonce) env input) input

local notation "src" => source base date pm pairing bp2 keyGen key sign issuer point nondegenerate fits configs req
variable (H : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (nonce input : ByteArray)

/-- The retained decision includes both the actual G9 score and the
registered BBS/EPH selection on the independently reconstructed envelope. -/
theorem source_pass (pk : Octets) (keyOK : pk = base.scope.issuerKey) (n : (req nonce).nonce = nonce)
    (env : Octets) (rebuilt : originalSourceEnvelope base configs
      (input,publishedRowsAt plan H sh input) = some env)
    (o : RegisteredWireOutput base date pm H)
    (read : readRegisteredWireOutput base date pm H (req nonce) env input = some o)
    (pass : ∀ i, publicCheckAt (profile := profile) base date pm H pairing bp2 sh fits i o) :
    (retainedReadAt (registeredMode1Reader base (fun _ _ => req)
      (fullEnvelope base configs plan src)) H sh profile pk nonce input).isSome = true := by
  apply (retained_iff configs plan (fun _ _ => req) src H sh profile pk nonce input).mpr
  constructor
  · have keyOk : ¬(pk ≠ base.scope.issuerKey ∨ (req nonce).nonce ≠ nonce) := by simp [keyOK,n]
    unfold source
    rw [ite_eq_right keyOk]
    rw [evalReadAfterDisclosurePublication,rebuilt]
    exact congrArg Option.isSome (liveRead_pass (profile := profile) base date pm pairing bp2 keyGen key sign issuer
      point nondegenerate sh fits (req nonce) H env input o read pass)
  · refine ⟨env,rebuilt,?_⟩
    obtain ⟨hr,he,hi⟩ := readRegisteredWireOutput_inputs base date pm H read
    rw [← hr,← he,← hi,o.originalRead]
    rfl
private theorem mapMCount {A B : Type} (f : A → Option B) (xs : List A) {ys : List B}
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst ys
    rfl
  | cons a rest ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    obtain ⟨b, _, hrem⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tail, ht, he⟩ := Option.bind_eq_some_iff.mp hrem
    cases he
    exact congrArg (· + 1) (ih ht)


variable (ctx : RegisteredFrameContext base date pm)
local notation "planH" => planOf [config ctx] base.scope.pluginIds
/-- The expected public disclosure values are a map of the given issuer
octets through the actual table. With no disclosures this requires no hash. -/
def Mapped : Prop := ctx.disclosedBytes.map (fun x => disclosureOctetsAt H (bytes x)) = row ctx

theorem rebuilt_wire (w : HonestWire ctx) (good : (config ctx).check = true)
    (mapping : Mapped base date pm H ctx) :
    originalSourceEnvelope base [config ctx] (w.presentation,publishedRowsAt planH H sh w.presentation) =
      some w.envelope := by
  let dw := frameDateRangeProof w.dateChallenge w.dateDigits
  let pw := framePolynomialPseudonymProof w.nym w.pmProof
  let ew := octets (w.eph.encode base.transfer)
  let a := ctx.canonicalBbs w.words w.bounds w.disclosedWidth w.committedWidth w.canonical
  have parsed : planH w.presentation = [ctx.disclosedBytes.map bytes] := by
    have hc : [config ctx].map (·.disclosedIndexes.length) = base.scope.disclosureCounts := by
      have count : ctx.disclosed.length = ctx.disclosedBytes.length := by
        have l := mapMCount _ _ ctx.disclosureRead
        rwa [List.length_zip, ← ctx.indexCount, min_self] at l
      simpa [config,count] using ctx.count
    unfold planOf fullEnvelopePlan fullEnvelopePresentation
    rw [hc]
    have parse : readAnnexPresentation base.scope.disclosureCounts base.scope.pluginIds w.presentation =
        some (ctx.raw w.words dw pw ew) := a.presentationRead
    rw [parse]
    rfl
  rw [publishedRowsAt_eq_disclosedScalarsAt,parsed]
  have rows : disclosedScalarsAt H [ctx.disclosedBytes.map bytes] = [row ctx] := by
    unfold Mapped at mapping
    simpa [disclosedScalarsAt,Function.comp_def] using mapping
  rw [rows]
  exact rebuild ctx w.words dw pw ew w.bounds w.disclosedWidth w.committedWidth w.canonical good

end
end DeviceBinding.AnonymousEnrollment.Search.Runtime.HonestSource
