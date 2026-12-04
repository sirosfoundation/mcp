-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.FullEnvelopeFraming
import DeviceBinding.BbsWireCanonical

namespace DeviceBinding.AcceptedTranscript

set_option maxHeartbeats 1500000

/-- The canonical values carried by one source credential row. The BBS
words have the independently registered counts for this credential. -/
structure CanonicalEnvelopeCredential (config : FullEnvelopeCredentialConfig)
    (credential : PresentationCredential) (mapped : List Nat) where
  configured : config.check = true
  disclosureCount : credential.disclosed.length = config.disclosedIndexes.length
  disclosures : List (Fin config.schemaWidth × BLSScalar)
  disclosedIndexes : disclosures.map (fun p => p.1.val) = config.disclosedIndexes
  disclosedValues : disclosures.map (fun p => p.2.val) = mapped
  disclosedOrdered : disclosures.Pairwise (fun left right => left.1 < right.1)
  disclosedFit : credential.disclosed.length ≤ config.schemaWidth
  committedFit : config.committedIndexes.length ≤ config.schemaWidth - credential.disclosed.length
  words : BbsProofWords (config.schemaWidth - credential.disclosed.length) config.committedIndexes.length
  proofFrame : credential.bbsProof = words.frame
  proofCanonical : words.Canonical

/-- The source row's public fields at the registered credential schema. -/
def CanonicalEnvelopeCredential.frameFields {config : FullEnvelopeCredentialConfig}
    {credential : PresentationCredential} {mapped : List Nat}
    (source : CanonicalEnvelopeCredential config credential mapped) : CredentialReadback :=
  ⟨config.issuerKey,frameCredentialHeader config.schemaWidth config.issuerSchema,
    frameDisclosures source.disclosures,
    ⟨config.schemaWidth,config.committedIndexes.flatMap (frameUint 2),source.words.commitmentBytes⟩⟩

/-- The independent canonical proof and disclosure words suffice to execute
    the original credential builder and read back its exact fields. -/
theorem CanonicalEnvelopeCredential.origin {config : FullEnvelopeCredentialConfig}
    {credential : PresentationCredential} {mapped : List Nat}
    (source : CanonicalEnvelopeCredential config credential mapped)
    (fit : (frameCredential source.frameFields).length < 256 ^ 4) :
    FullEnvelopeCredentialOrigin config credential mapped source.frameFields := by
  have cfg := (Bool.and_eq_true_iff.mp source.configured).1
  have width : config.schemaWidth ≤ 128 := (of_decide_eq_true cfg).1
  have committed : readBbsCommitmentBytes config.schemaWidth credential.disclosed.length
      config.committedIndexes.length credential.bbsProof = some source.frameFields.core.points := by
    rw [source.proofFrame,readBbsCommitmentBytes,readBbsProofWords_frame source.words
      source.disclosedFit source.committedFit width source.proofCanonical]
    rfl
  have values := congrArg List.length source.disclosedValues
  have indexes := congrArg List.length source.disclosedIndexes
  simp only [List.length_map] at values indexes
  exact ⟨source.configured,source.disclosureCount,values.symm.trans indexes,rfl,rfl,rfl,
    ⟨source.disclosures,source.disclosedIndexes,source.disclosedValues,source.disclosedOrdered,rfl,
      readDisclosures_frame source.disclosures (width.trans (by decide)) source.disclosedOrdered⟩,
    rfl,committed,fit,readCredentialFields_frame_of_length _ (width.trans_lt (by decide)) fit⟩

/-- Build the envelope of the original wire from the source reader's
    canonical raw frame and per-credential fields. The reader runs with
    the same credential disclosure counts and plugin positions. -/
theorem buildFullEnvelope_of_canonicalSourceRows {context : Octets} {configs : List FullEnvelopeCredentialConfig}
    {pluginIds : List Octets} {input : ByteArray} {mapped : List (List Nat)} {parsed : PresentationReadback}
    {rows : List CredentialReadback}
    (hContext : context.length < 256 ^ 4) (hFrame : frameAnnexPresentation parsed = octets input)
    (hSize : input.size ≤ 2 ^ 22)
    (hCredentialCount : 1 ≤ parsed.credentials.length ∧ parsed.credentials.length ≤ 8)
    (hPluginCount : parsed.plugins.length ≤ 16)
    (hCredentials : ∀ credential ∈ parsed.credentials, credential.fitsFrame)
    (hPlugins : ∀ plugin ∈ parsed.plugins, plugin.fitsFrame)
    (hDisclosures : parsed.credentials.map (fun entry => entry.disclosed.length) = configs.map (·.disclosedIndexes.length))
    (hIds : parsed.plugins.map PresentationPlugin.id = pluginIds)
    (mappedCount : mapped.length = configs.length) (rowCount : rows.length = configs.length)
    (source : ∀ (i : Nat) config credential values row, configs[i]? = some config →
      parsed.credentials[i]? = some credential → mapped[i]? = some values → rows[i]? = some row →
      ∃ canonical : CanonicalEnvelopeCredential config credential values,
        canonical.frameFields = row ∧ (frameCredential row).length < 256 ^ 4) :
    fullEnvelopePresentation configs pluginIds input = some parsed ∧
      buildFullEnvelope context configs pluginIds input mapped = some (frameEnvelope ⟨context,rows.map frameCredential⟩) := by
  have read : fullEnvelopePresentation configs pluginIds input = some parsed :=
    readAnnexPresentation_frame hFrame hSize hCredentialCount hPluginCount hCredentials hPlugins hDisclosures hIds
  have count := congrArg List.length hDisclosures
  simp only [List.length_map] at count
  refine ⟨read,buildFullEnvelope_of_origins hContext (count ▸ hCredentialCount.2) read mappedCount rowCount ?_⟩
  intro i config credential values row hConfig hCredential hValues hRow
  obtain ⟨canonical,rfl,fit⟩ := source i config credential values row hConfig hCredential hValues hRow
  exact canonical.origin fit

end DeviceBinding.AcceptedTranscript
