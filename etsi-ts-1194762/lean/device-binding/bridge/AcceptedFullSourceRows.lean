-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DecoratedFullEnvelopeSource
import DecoratedSelectedRead
import DeviceBinding.FullEnvelopeSourceRows
import DeviceBinding.BbsSourceWords

namespace DeviceBinding.AcceptedTranscript

open SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

/-- The structural result of the full source parse. Each credential
    witness can be constructed from the admitted CD5 source words using
    `CanonicalEnvelopeCredential.of_sourceWords`. -/
structure AcceptedFullSourceRows (context : Octets) (configs : List FullEnvelopeCredentialConfig)
    (plugins : List Octets) (input : ByteArray) (mapped : List (List Nat)) where
  presentation : PresentationReadback
  rows : List CredentialReadback
  contextBound : context.length < 256 ^ 4
  reframe : frameAnnexPresentation presentation = octets input
  size : input.size ≤ 2 ^ 22
  credentialCount : 1 ≤ presentation.credentials.length ∧ presentation.credentials.length ≤ 8
  pluginCount : presentation.plugins.length ≤ 16
  credentialBounds : ∀ credential ∈ presentation.credentials, credential.fitsFrame
  pluginBounds : ∀ plugin ∈ presentation.plugins, plugin.fitsFrame
  disclosureCounts : presentation.credentials.map (fun entry => entry.disclosed.length) =
    configs.map (·.disclosedIndexes.length)
  pluginIds : presentation.plugins.map PresentationPlugin.id = plugins
  mappedCount : mapped.length = configs.length
  rowCount : rows.length = configs.length
  credentialRows : ∀ (i : Nat) config credential values row, configs[i]? = some config →
    presentation.credentials[i]? = some credential → mapped[i]? = some values → rows[i]? = some row →
    ∃ canonical : CanonicalEnvelopeCredential config credential values,
      canonical.frameFields = row ∧ (frameCredential row).length < 256 ^ 4

def AcceptedFullSourceRows.envelope {context : Octets} {configs : List FullEnvelopeCredentialConfig}
    {plugins : List Octets} {input : ByteArray} {mapped : List (List Nat)}
    (source : AcceptedFullSourceRows context configs plugins input mapped) : Octets :=
  frameEnvelope ⟨context, source.rows.map frameCredential⟩

theorem AcceptedFullSourceRows.build {context : Octets} {configs : List FullEnvelopeCredentialConfig}
    {plugins : List Octets} {input : ByteArray} {mapped : List (List Nat)}
    (source : AcceptedFullSourceRows context configs plugins input mapped) :
    fullEnvelopePresentation configs plugins input = some source.presentation ∧
      buildFullEnvelope context configs plugins input mapped = some source.envelope :=
  buildFullEnvelope_of_canonicalSourceRows source.contextBound source.reframe source.size source.credentialCount
    source.pluginCount source.credentialBounds source.pluginBounds source.disclosureCounts source.pluginIds
    source.mappedCount source.rowCount source.credentialRows

variable {limbs coreCount L : Nat} {base : BbsEphRequest limbs coreCount L} {request : AnnexPresentationRequest}

/-- Construct the selected canonical native readback before running any
    native parse or verifier. The checked full source row supplies
    strict disclosure order, hence the actual callback values. -/
theorem AcceptedFullSourceRows.selected (registration : AnnexRequestRegistration base request)
    {configs : List FullEnvelopeCredentialConfig} {input : ByteArray} {mapped : List (List Nat)}
    (source : AcceptedFullSourceRows registration.native.scope.context configs registration.native.scope.pluginIds
      input mapped)
    (scope : FullEnvelopeRegisteredScope registration.native configs)
    {credential : PresentationCredential} {values : List Nat}
    (credentialAt : source.presentation.credentials[registration.native.layout.credentialIndex]? = some credential)
    (valuesAt : mapped[registration.native.layout.credentialIndex]? = some values)
    (issuer : readBlsIssuerKey (bytes registration.native.scope.issuerKey) = some registration.native.issuer) :
    let rebound := registration.withOutputDisclosures
      (disclosureMapFromOutput registration.native.scope.disclosureIndexes credential.disclosed values)
    ∃ readback : CanonicalSelectedBbsReadback rebound.native source.envelope input,
      readback.presentation = source.presentation ∧ readback.credential = credential ∧
      readback.disclosures = registration.native.scope.disclosureIndexes.zip (values.map fun n : Nat => (n : BLSScalar)) ∧
      scope.config.check = true := by
  intro rebound
  let r := registration.native
  have rowIndex : r.layout.credentialIndex < source.rows.length := by
    rw [source.rowCount]
    by_contra absent
    have entry := scope.selectedAt
    rw [List.getElem?_eq_none (Nat.le_of_not_gt absent)] at entry
    cases entry
  let row := source.rows[r.layout.credentialIndex]
  have atRow : source.rows[r.layout.credentialIndex]? = some row := List.getElem?_eq_getElem rowIndex
  obtain ⟨canonical, _, _⟩ := source.credentialRows _ _ _ _ _ scope.selectedAt credentialAt valuesAt atRow
  have strict : (r.scope.disclosureIndexes.map Fin.val).Pairwise (· < ·) := by
    rw [← scope.disclosed, ← canonical.disclosedIndexes]
    exact List.pairwise_map.mpr canonical.disclosedOrdered
  have distinct : r.scope.disclosureIndexes.Nodup :=
    (List.pairwise_map.mp strict).imp (fun lt eq => (Nat.ne_of_lt lt) (congrArg Fin.val eq))
  let registered : FullEnvelopeRegisteredScope rebound.native configs :=
    ⟨scope.disclosureCounts, scope.config, scope.selectedAt, scope.width, scope.issuer, scope.schema,
      scope.disclosed, scope.committed⟩
  exact fullEnvelope_canonicalSelectedReadback rebound registered source.build.2 source.build.1 credentialAt valuesAt issuer
    (fun _ _ _ => disclosureMapFromOutput_of_scalar_row distinct)

/-- Bind the source envelope and selected canonical readback to the
    exact raw input used by the numerical theorem. -/
theorem AcceptedFullSourceRows.selected_forRaw (registration : AnnexRequestRegistration base request)
    {configs : List FullEnvelopeCredentialConfig} {raw : DecoratedWire}
    (source : AcceptedFullSourceRows registration.native.scope.context configs
      registration.native.scope.pluginIds raw.1 raw.2)
    (scope : FullEnvelopeRegisteredScope registration.native configs)
    {credential : PresentationCredential} {values : List Nat}
    (credentialAt : source.presentation.credentials[registration.native.layout.credentialIndex]? = some credential)
    (valuesAt : raw.2[registration.native.layout.credentialIndex]? = some values)
    (issuer : readBlsIssuerKey (bytes registration.native.scope.issuerKey) = some registration.native.issuer) :
    let envelope := fun wire : DecoratedWire => buildFullEnvelope registration.native.scope.context configs
      registration.native.scope.pluginIds wire.1 wire.2
    let decorated := supplyEnvelope envelope raw
    let rebound := registration.withOutputDisclosures
      (disclosureMapFromOutput registration.native.scope.disclosureIndexes credential.disclosed values)
    envelope raw = some decorated.1.envelope ∧
      ∃ readback : CanonicalSelectedBbsReadback rebound.native decorated.1.envelope raw.1,
        readback.presentation = source.presentation ∧ readback.credential = credential ∧
        readback.disclosures = registration.native.scope.disclosureIndexes.zip (values.map fun n : Nat => (n : BLSScalar)) ∧
        scope.config.check = true := by
  intro envelope decorated rebound
  have built : envelope raw = some source.envelope := source.build.2
  have env : decorated.1.envelope = source.envelope := by
    change (envelope raw).getD [] = _
    rw [built]
    rfl
  refine ⟨built.trans (congrArg some env.symm), ?_⟩
  rw [env]
  exact source.selected registration scope credentialAt valuesAt issuer

end DeviceBinding.AcceptedTranscript

#print axioms DeviceBinding.AcceptedTranscript.AcceptedFullSourceRows.selected

#print axioms DeviceBinding.AcceptedTranscript.AcceptedFullSourceRows.selected_forRaw
