-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredSearchFinal
import DeviceBinding.AnonymousSearchRuntimeAdmission

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
open scoped Classical
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

variable {L limbs N : Nat} (base : BbsEphRequest limbs N L)

/-- Read the device binding tail from the selected EPH plugin in the
original presentation. The fixed registered parser needs no envelope or
dynamic nonce to locate and decode these bytes. -/
def readDeviceTail (wire : ByteArray) : Option DeviceBindingTailBytes := do
  let fields ← readAnnexPresentation base.scope.disclosureCounts base.scope.pluginIds wire
  let plugin ← fields.plugins[base.layout.pluginIndex]?
  (readEPH limbs base.transfer (bytes plugin.proof)).map (·.tail)

private theorem readBbsEphOutput_presentation {r : BbsEphRequest limbs N L}
    {env : Octets} {wire : ByteArray} {out : BbsEphOutput r}
    (seen : readBbsEphOutput r env wire = some out) :
    out.presentation = wire := by
  unfold readBbsEphOutput at seen
  split at seen
  · cases seen
  · split at seen
    · cases seen
    · split at seen
      · cases Option.some.inj seen
        rfl
      · cases seen

/-- The selected original wire decodes to exactly the first-message bytes
retained by the concrete verifier. This uses the same EPH byte parser on
the selected plugin, independently of the BBS verifier envelope. -/
theorem readDeviceTail_of_registered {request : AnnexPresentationRequest} {env : Octets} {wire : ByteArray}
    (reg : AnnexRequestRegistration base request) (out : BbsEphOutput reg.native)
    (seen : readRegisteredBbsEphOutput base request env wire = some ⟨reg,out⟩) :
    readDeviceTail base wire = some ((bbsEphDevicePort reg.native).first out).val := by
  unfold readRegisteredBbsEphOutput at seen
  rw [reg.read] at seen
  change (readBbsEphOutput reg.native env wire >>= fun o =>
    some (⟨reg,o⟩ : (r : AnnexRequestRegistration base request) × BbsEphOutput r.native)) = some ⟨reg,out⟩ at seen
  obtain ⟨o, read, same⟩ := Option.bind_eq_some_iff.mp seen
  have oe : o = out := by
    cases Option.some.inj same
    rfl
  subst o
  have presentation : out.presentation = wire := readBbsEphOutput_presentation read
  have proof := (retainConcreteAnnexEnvelope_original out.retained.retentionRead).2.2
  obtain ⟨eph,fields,witness,_,_,_,exactBytes,_⟩ := retainEPH_binding out.retained.retained.2.wire.parsed
  have parsed : readEPH limbs base.transfer (bytes out.retained.plugin.proof) = some eph := by
    change readEPH limbs reg.native.transfer (bytes out.retained.plugin.proof) = some eph
    rw [← proof]
    exact witness
  have first : out.retained.retained.2.wire.first.val = eph.tail := congrArg Prod.snd exactBytes
  have whole : readAnnexPresentation base.scope.disclosureCounts base.scope.pluginIds wire =
      some out.retained.presentation := by
    simpa only [presentation, AnnexRequestRegistration.native] using out.retained.presentationRead
  have selected : out.retained.presentation.plugins[base.layout.pluginIndex]? = some out.retained.plugin :=
    out.retained.pluginAt
  unfold readDeviceTail
  rw [whole]
  change (out.retained.presentation.plugins[base.layout.pluginIndex]?.bind fun plugin =>
    (readEPH limbs base.transfer (bytes plugin.proof)).map (·.tail)) = _
  rw [selected]
  change (readEPH limbs base.transfer (bytes out.retained.plugin.proof)).map (·.tail) = _
  rw [parsed]
  exact congrArg some first.symm

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable {K : Type} (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
variable (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
variable (issuer : ConfiguredBbsPublicKey (base.issuerSetup bp2)) (point : issuer.point = base.issuer)
variable (nondegenerate : ∀ a : BlsG1, pairing a bp2 = 0 → a = 0)
variable (other : Fin 2 → ScalarVerifierPort (SelectedOutput base))
variable (plugins : (i : Fin 2) → ScalarPluginPort (other i) base.pedersen)
variable (ok : SelectedOutput base → Bool)
local notation "I" => (base.issuerSetup bp2).issuerModel keyGen key sign
local notation "RuntimeVerifier" => verifier base pairing bp2 keyGen key sign issuer point nondegenerate other plugins ok
local notation "parsed" => parsedTail base pairing bp2 keyGen key sign issuer point nondegenerate other plugins ok
local notation "PK" => ConfiguredBbsPublicKey (base.issuerSetup bp2)
/-- The concrete runtime ports and the byte-only selected EPH tail give all
three registered search addresses on every successful original dispatch. -/
theorem nativeCenterAddresses
    (request : Profile → ConfiguredBbsPublicKey (base.issuerSetup bp2) → ByteArray → AnnexPresentationRequest) :
    NativeCenterAddresses base I RuntimeVerifier parsed request (readDeviceTail base) := by
  intro p pk nonce wire env reg out seen
  let original : SelectedOutput base := ⟨reg.native.nonce,out⟩
  let checked : WidthChecked base := ⟨original,reg.native_bounds.2.2.2.1⟩
  refine ⟨message base pairing bp2 keyGen key sign issuer point nondegenerate other plugins ok original, ?_, ?_⟩
  · exact congrArg Prod.snd (scalarAddress base pairing bp2 keyGen key sign issuer point nondegenerate other plugins ok checked)
  · have sameBytes := (parsedTail base pairing bp2 keyGen key sign issuer point nondegenerate other plugins ok).sameBytes original
    exact (readDeviceTail_of_registered base reg out seen).trans (congrArg some sameBytes.symm)

end DeviceBinding.AnonymousEnrollment.Search.Runtime

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

/-- Specialize the all-in search bound to the concrete registered runtime
ports and the public device-tail reader. -/
theorem registeredRuntimeSearchRun_miss_le
    {L limbs N honest controlled : Nat} {State Nonce K GT : Type} [SampleableType Nonce]
    [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    (base : BbsEphRequest limbs N L)
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
    (signer : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
    (issuer : ConfiguredBbsPublicKey (base.issuerSetup bp2)) (issuerPoint : issuer.point = base.issuer)
    (nondegenerate : ∀ a : BlsG1, pairing a bp2 = 0 → a = 0)
    (other : Fin 2 → ScalarVerifierPort (SelectedOutput base))
    (plugins : (i : Fin 2) → ScalarPluginPort (other i) base.pedersen)
    (ok : SelectedOutput base → Bool)
    (schema : Schema L base.transfer.bx limbs)
    (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
    (pre : ConfiguredBbsPublicKey (base.issuerSetup bp2) → (Owner honest controlled → PublicKey) →
      OracleComp (IssueClient honest controlled L BlsG1) State)
    (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
    (encode : Nonce → AnnexVerifierNonce)
    (req : Profile → ConfiguredBbsPublicKey (base.issuerSetup bp2) → ByteArray → AnnexPresentationRequest)
    (source : Profile → ConfiguredBbsPublicKey (base.issuerSetup bp2) → ByteArray → ByteArray →
      OracleComp VerifierReads (Option Octets))
    (logs : Logs honest) (p : Profile)
    (fits : base.transfer.bc ≤ 256) (fitI : limbs*base.transfer.reps ≤ 65536)
    (check : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)
    (S T U V : Nat) (encodeInj : Function.Injective encode)
    (sameNonce : ∀ (p : Profile) (pk : ConfiguredBbsPublicKey (base.issuerSetup bp2)) (n : Nonce), (req p pk (encode n).val).nonce = (encode n).val)
    (qKeys qIssue h s r ht hx hb hs : Nat)
    (keyBound : ∀ pub, IsQueryBoundP (choose pub) prefixHashQuery qKeys)
    (issueBound : ∀ (pk : ConfiguredBbsPublicKey (base.issuerSetup bp2)) owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ (pk : ConfiguredBbsPublicKey (base.issuerSetup bp2)) n wire, IsQueryBoundP (source p pk (encode n).val wire) (fun _ => True) r)
    (ν : ENNReal) (noncePoint : ∀ n, Pr{let x ← $ᵗ Nonce}[x = n] ≤ ν) :
    let runtimeIssuer := (base.issuerSetup bp2).issuerModel keyGen key signer
    let runtimeVerifier := verifier base pairing bp2 keyGen key signer issuer issuerPoint nondegenerate other plugins ok
    let runtimeTail := parsedTail base pairing bp2 keyGen key signer issuer issuerPoint nondegenerate other plugins ok
    let qPre := qKeys + qIssue
    let qOriginal := 3*h + s + r + 3 + fieldRoleCount p
    let Q := qPre + registeredSearchRowsSHA base p S T U V h s r + registeredFieldB0Extra p U
    Pr{let z ← registeredSearchRun base runtimeIssuer runtimeVerifier runtimeTail req source schema choose pre wallet
        encode logs p S T U V}[rowsSearchMiss base p fits check z.1 S T U V] ≤
      registeredSearchSamplingLoss base p (3*h+s) (r+registeredSearchNativeReadCap base p) (h+2*r+1) ht hx hb hs S T U V +
      ((qPre : ENNReal) * ν + ((qPre : ENNReal) * ν + (qOriginal : ENNReal) *
        (((9 * qPre : Nat) : ENNReal) / (2 ^ 256 : ENNReal)))) +
      ((Q * (Q - 1) / 2 : Nat) : ENNReal) * (2 * (2^256 : ENNReal)⁻¹) := by
  intro runtimeIssuer runtimeVerifier runtimeTail qPre qOriginal Q
  exact registeredSearchRun_miss_le base runtimeIssuer runtimeVerifier runtimeTail req source schema choose pre wallet
    encode logs p fits fitI check S T U V (readDeviceTail base)
    (nativeCenterAddresses base pairing bp2 keyGen key signer issuer issuerPoint nondegenerate other plugins ok req)
    encodeInj sameNonce pairing bp2 qKeys qIssue h s r ht hx hb hs keyBound issueBound walletBound signBound
    sourceBound ν noncePoint

end DeviceBinding.AnonymousEnrollment.Search.Runtime
