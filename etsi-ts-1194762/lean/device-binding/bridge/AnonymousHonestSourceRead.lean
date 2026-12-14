-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerReaderBoundary
import AnonymousIssuerDeploymentAccountability
import DeviceBinding.G9PhysicalReadback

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


namespace HonestSource
variable {PK : Type} (configs : List FullEnvelopeCredentialConfig)
    (plan : ByteArray → List (List ByteArray))
    (req : Profile → PK → ByteArray → AnnexPresentationRequest)
    (read : Profile → PK → ByteArray → ByteArray → OracleComp VerifierReads (Option ByteArray))
    (H : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (p : Profile)
    (pk : PK) (nonce wire : ByteArray)

/-- The optional source result is used only as a veto. The envelope comes
from the actual bytes and the registered disclosure queries, even on a hit. -/
theorem envelope_eval :
    evalVerifierReads H sh (fullEnvelope base configs plan read p pk nonce wire) =
    (evalVerifierReads H sh (read p pk nonce wire)).bind (fun _ =>
      originalSourceEnvelope base configs (wire,publishedRowsAt plan H sh wire)) := by
  have bind {X Y : Type} (x : OracleComp VerifierReads X) (k : X → OracleComp VerifierReads Y) :
      evalVerifierReads H sh (x >>= k) = evalVerifierReads H sh (k (evalVerifierReads H sh x)) := by
    simp only [evalVerifierReads,simulateQ_bind]
    rfl
  unfold fullEnvelope
  rw [bind]
  cases evalVerifierReads H sh (read p pk nonce wire) with
  | none => rfl
  | some _ =>
    change evalVerifierReads H sh (readAfterDisclosurePublication plan Prod.mk
      (fun w => pure (originalSourceEnvelope base configs w)) wire) = _
    rw [evalReadAfterDisclosurePublication]
    rfl

theorem retained_iff :
    (retainedReadAt (registeredMode1Reader base req (fullEnvelope base configs plan read))
      H sh p pk nonce wire).isSome = true ↔
    (evalVerifierReads H sh (read p pk nonce wire)).isSome = true ∧
    ∃ env, originalSourceEnvelope base configs (wire,publishedRowsAt plan H sh wire) = some env ∧
      (readRegisteredBbsEphOutput base (req p pk nonce) env wire).isSome = true := by
  unfold retainedReadAt registeredMode1Reader
  have emap {X Y : Type} (f : X → Y) (x : OracleComp VerifierReads X) :
      evalVerifierReads H sh (f <$> x) = f (evalVerifierReads H sh x) := by
    simp only [evalVerifierReads,simulateQ_map]
    rfl
  rw [emap,envelope_eval]
  rw [Option.isSome_map]
  change (do
    let env ← (evalVerifierReads H sh (read p pk nonce wire)).bind (fun _ =>
      originalSourceEnvelope base configs (wire,publishedRowsAt plan H sh wire))
    let ⟨reg,o⟩ ← readRegisteredBbsEphOutput base (req p pk nonce) env wire
    pure (canonicalAcceptedView (bbsEphDevicePort reg.native) o o.bbs.statement.domain
      (reg.native.layout.layout.indexes ∘ reg.native.layout.layout.position)) :
    Option (AcceptedView BlsG1 L limbs)).isSome = true ↔ _
  cases evalVerifierReads H sh (read p pk nonce wire) with
  | none => simp
  | some target =>
    cases he : originalSourceEnvelope base configs (wire,publishedRowsAt plan H sh wire) with
    | none => simp
    | some env =>
      cases h : readRegisteredBbsEphOutput base (req p pk nonce) env wire <;> simp [h]

end HonestSource
end DeviceBinding.AnonymousEnrollment.Search.Runtime
