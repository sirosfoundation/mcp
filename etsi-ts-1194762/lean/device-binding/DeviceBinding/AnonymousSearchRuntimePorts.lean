-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchPickedMatched
import DeviceBinding.G9BbsPort
import DeviceBinding.AnonymousRegisteredExperiment

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {L limbs N : Nat} (base : BbsEphRequest limbs N L)
local notation "Out" => SelectedOutput base
abbrev WidthChecked := {o : SelectedOutput base // o.1.size ≤ 64}

/-- Registration checks the 64-byte upper bound before retaining any
output. The empty branch totalizes the proof-only BBS statement for raw
values outside that checked image. -/
def boundedNonce (n : ByteArray) : { n : ByteArray // n.size ≤ 64 } :=
  if h : n.size ≤ 64 then ⟨n,h⟩ else ⟨ByteArray.empty,by decide⟩

theorem boundedNonce_checked (o : WidthChecked base) : boundedNonce o.val.1 = ⟨o.val.1,o.property⟩ := by
  simp [boundedNonce,o.property]

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
local notation "R" => G9.runtimeBbsVerifierPort base pairing bp2
  (fun o : WidthChecked base => o.val) (fun o => o.property)

/-- The same original BBS proof and nonce-specific G9 public statement
on the registered output type. Every physical dispatch returns a checked
nonce, where the statement is exactly the existing runtime port. -/
def bbsPort : ScalarVerifierPort Out where
  Stmt := (R).Stmt
  Proof := (R).Proof
  Commit := (R).Commit
  fs := (R).fs
  statement o := ⟨BbsPortStatement.ofNative L N o.2.bbs.statement,boundedNonce o.1⟩
  proof o := o.2.bbs.proof
  payload := (R).payload
  payload_inj := (R).payload_inj

theorem bbsPort_checked (o : WidthChecked base) :
    (bbsPort base pairing bp2).statement o.val = (R).statement o ∧
    (bbsPort base pairing bp2).proof o.val = (R).proof o := by
  change G9.RuntimeBbsStatement.mk _ (boundedNonce o.val.1) = G9.RuntimeBbsStatement.mk _ ⟨o.val.1,o.property⟩ ∧ _
  rw [boundedNonce_checked]
  exact ⟨rfl,rfl⟩

variable {K : Type} (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
variable (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
variable (issuer : ConfiguredBbsPublicKey (base.issuerSetup bp2)) (point : issuer.point = base.issuer)
variable (nondegenerate : ∀ a : BlsG1, pairing a bp2 = 0 → a = 0)
local notation "I" => (base.issuerSetup bp2).issuerModel keyGen key sign
local notation "C" => G9.runtimeBbsCorePort base pairing bp2 (fun o : WidthChecked base => o.val) (fun o => o.property)
  keyGen key sign issuer point nondegenerate
variable (other : Fin 2 → ScalarVerifierPort (SelectedOutput base))
variable (plugins : (i : Fin 2) → ScalarPluginPort (other i) base.pedersen)
variable (ok : SelectedOutput base → Bool)

/-- Build the nonce-indexed verifier on the actual registered row's output.
The issuer port, pairing soundness and two additional registered slots are
the deployment's independently configured interfaces. -/
noncomputable def verifier : PreNonceVerifier BlsG1 TomPoint Out limbs N L base.transfer I base.pedersen :=
  ⟨G9.deviceCodec base, G9.runtimeDevicePort base id,
   (fun i => Fin.cases (motive := fun _ => ScalarVerifierPort Out) (bbsPort base pairing bp2) other i),
   (by
     change ScalarCorePort (bbsPort base pairing bp2) I base.pedersen
     exact ⟨(C).sg,(C).commitments,(C).committedIndexes,(C).disclosed,(C).domain,(C).pk,(C).extract,(C).sound⟩),
   (fun i => plugins i),ok⟩

local notation "V" => verifier base pairing bp2 keyGen key sign issuer point nondegenerate other plugins ok
local notation "D" => G9.runtimeDevicePort base id

noncomputable def parsedTail : ParsedBindingTail base.pedersen V where
  tail o := (wireTail_digest_preimage ((G9.deviceCodec base).first_decodes ((D).first o))).exists.choose
  sameBytes o := (wireTail_digest_preimage ((G9.deviceCodec base).first_decodes ((D).first o))).exists.choose_spec

theorem message (o : Out) : innerMessage base.pedersen V o =
    (signingTarget (bbsEphDevicePort {base with nonce := o.1}) o.2).message := rfl

theorem sameView (o : Out) (domain : BLSScalar) (indexes : Fin limbs → Fin L) :
    canonicalAcceptedView (bbsEphDevicePort {base with nonce := o.1}) o.2 domain indexes =
      canonicalAcceptedView (G9.runtimeDevicePort base id) o domain indexes := by
  unfold canonicalAcceptedView
  congr 1
  funext j
  change _ = (DeviceCanonicalCodecs.Stmt.decoded (G9.deviceCodec base) (G9.toDeviceStmt base _)).coreCommitments _
  rw [G9.decoded_toDeviceStmt]
  rfl

theorem configuration (o : Out) (width : o.1.size ≤ 64) :
    (V).core.pk (((V).scalar 0).statement o) = issuer ∧
    (V).core.domain (((V).scalar 0).statement o) = issuer.domain ∧
    (V).core.commitments (((V).scalar 0).statement o) =
      List.ofFn (DeviceCanonicalCodecs.Stmt.decoded (V).codec ((V).device.statement o)).coreCommitments ∧
    (V).core.committedIndexes (((V).scalar 0).statement o) = List.ofFn base.layout.layout.indexes := by
  let checked : WidthChecked base := ⟨o,width⟩
  have observed := (bbsPort_checked base pairing bp2 checked).1
  change (C).pk ((bbsPort base pairing bp2).statement o) = issuer ∧
    (C).domain ((bbsPort base pairing bp2).statement o) = issuer.domain ∧
    (C).commitments ((bbsPort base pairing bp2).statement o) =
      List.ofFn (DeviceCanonicalCodecs.Stmt.decoded (G9.deviceCodec base) ((G9.runtimeDevicePort base id).statement o)).coreCommitments ∧
    (C).committedIndexes ((bbsPort base pairing bp2).statement o) = List.ofFn base.layout.layout.indexes
  rw [show (bbsPort base pairing bp2).statement o = (R).statement checked from observed]
  have sameKey : o.2.configuredPublicKey bp2 = issuer := ConfiguredBbsPublicKey.eq_iff_point.mpr point.symm
  exact ⟨rfl, congrArg ConfiguredBbsPublicKey.domain sameKey,
    G9.runtimeBbsCommitments_original base pairing bp2 (fun u : WidthChecked base => u.val) (fun u => u.property) checked,rfl⟩

end DeviceBinding.AnonymousEnrollment.Search.Runtime
