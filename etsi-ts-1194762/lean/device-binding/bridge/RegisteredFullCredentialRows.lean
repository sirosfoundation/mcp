-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import RegisteredBbsSourceColumns

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves

open AcceptedTranscript

/-- The source credential statement fields, with the original mapped scalars
and interpreted commitment points in the registered index order. -/
def originalCredentialFields (config : FullEnvelopeCredentialConfig) (mapped : List Nat)
    (commitments : List BlsG1) : CredentialReadback :=
  ⟨config.issuerKey, frameCredentialHeader config.schemaWidth config.issuerSchema,
   (config.disclosedIndexes.zip mapped).flatMap (fun entry => frameUint 2 entry.1 ++ frameUint 32 entry.2),
   ⟨config.schemaWidth, config.committedIndexes.flatMap (frameUint 2), commitments.flatMap serializeG1⟩⟩

/-- Structural guards of one original accepted ACL2 credential row. The mode
and selected plugin play no role in the credential statement construction. -/
structure OriginalCredentialRow (config : FullEnvelopeCredentialConfig)
    (credential : PresentationCredential) (mapped : List Nat) where
  columns : BbsSourceColumns (config.schemaWidth - credential.disclosed.length) config.committedIndexes.length
  original : columns.frame = credential.bbsProof
  width : config.schemaWidth ≤ 128
  issuerWidth : config.issuerKey.length = 96
  disclosureCount : credential.disclosed.length = config.disclosedIndexes.length
  mappedCount : mapped.length = config.disclosedIndexes.length
  disclosedOrdered : config.disclosedIndexes.Pairwise (· < ·)
  committedOrdered : config.committedIndexes.Pairwise (· < ·)
  disclosedRange : ∀ i ∈ config.disclosedIndexes, i < config.schemaWidth
  committedRange : ∀ i ∈ config.committedIndexes, i < config.schemaWidth
  disjoint : ∀ i ∈ config.committedIndexes, i ∉ config.disclosedIndexes
  disclosedFit : credential.disclosed.length ≤ config.schemaWidth
  committedFit : config.committedIndexes.length ≤ config.schemaWidth - credential.disclosed.length
  mappedRange : ∀ x ∈ mapped, x < blsOrder
  first : ∀ p ∈ columns.first, p ≠ 0
  commitments : ∀ p ∈ columns.commitments, p ≠ 0
  responses : ∀ x ∈ columns.responses, 0 < x ∧ x < blsOrder
  openings : ∀ x ∈ columns.openingsAndChallenge, 0 < x ∧ x < blsOrder
  frameBound : (frameCredential (originalCredentialFields config mapped columns.commitments)).length < 256 ^ 4

private theorem alignedDisclosures {width : Nat} {indices values : List Nat}
    (count : values.length = indices.length) (indexRange : ∀ i ∈ indices, i < width)
    (valueRange : ∀ v ∈ values, v < blsOrder) :
    ∃ pairs : List (Fin width × BLSScalar),
      pairs.map (fun p => p.1.val) = indices ∧ pairs.map (fun p => p.2.val) = values := by
  induction indices generalizing values with
  | nil =>
    cases values with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons v values => simp at count
  | cons i indices ih =>
    cases values with
    | nil => simp at count
    | cons v values =>
      have hi := indexRange i List.mem_cons_self
      have hv := valueRange v List.mem_cons_self
      obtain ⟨tail, hIndices, hValues⟩ := ih (by simpa using count)
        (fun j hj => indexRange j (List.mem_cons_of_mem _ hj))
        (fun w hw => valueRange w (List.mem_cons_of_mem _ hw))
      let _ : NeZero blsOrder := ⟨by decide⟩
      refine ⟨(⟨i, hi⟩, (v : BLSScalar)) :: tail, ?_, ?_⟩
      · simp only [List.map_cons, hIndices]
      · simp only [List.map_cons, hValues, ZMod.val_natCast, Nat.mod_eq_of_lt hv]

private theorem frameDisclosures_columns {width : Nat} (pairs : List (Fin width × BLSScalar)) :
    frameDisclosures pairs = ((pairs.map (fun p => p.1.val)).zip (pairs.map (fun p => p.2.val))).flatMap
      (fun p => frameUint 2 p.1 ++ frameUint 32 p.2) := by
  induction pairs with
  | nil => rfl
  | cons pair pairs ih =>
    change (frameUint 2 pair.1.val ++ frameUint 32 pair.2.val) ++ frameDisclosures pairs = _
    rw [ih]
    rfl

namespace OriginalCredentialRow

variable {config : FullEnvelopeCredentialConfig} {credential : PresentationCredential} {mapped : List Nat}

def row (source : OriginalCredentialRow config credential mapped) : CredentialReadback :=
  originalCredentialFields config mapped source.columns.commitments

theorem configured (source : OriginalCredentialRow config credential mapped) : config.check = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true ⟨source.width, source.issuerWidth, source.committedOrdered⟩,
    List.all_eq_true.mpr ?_⟩
  intro i hi
  simp [source.committedRange i hi, source.disjoint i hi]

/-- The original index and scalar lists determine the typed disclosure pairs.
The original CD5 columns supply the canonical proof and commitment bytes. -/
theorem canonical (source : OriginalCredentialRow config credential mapped) :
    ∃ canonical : CanonicalEnvelopeCredential config credential mapped,
      canonical.frameFields = source.row ∧ (frameCredential source.row).length < 256 ^ 4 := by
  obtain ⟨pairs, hIndices, hValues⟩ := alignedDisclosures source.mappedCount source.disclosedRange source.mappedRange
  have hOrder : pairs.Pairwise (fun left right => left.1 < right.1) := by
    have original := source.disclosedOrdered
    rw [← hIndices, List.pairwise_map] at original
    exact original
  obtain ⟨hProof, hFrame, _⟩ := source.columns.readProofWords source.original source.first source.commitments
    source.responses source.openings source.disclosedFit source.committedFit source.width
  let canonical : CanonicalEnvelopeCredential config credential mapped :=
    ⟨source.configured, source.disclosureCount, pairs, hIndices, hValues, hOrder,
      source.disclosedFit, source.committedFit, source.columns.words.native serializeG1 id, hFrame.symm, hProof⟩
  refine ⟨canonical, ?_, source.frameBound⟩
  have hDisclosures := frameDisclosures_columns pairs
  rw [hIndices, hValues] at hDisclosures
  have hCommitments : canonical.words.commitmentBytes = source.columns.commitments.flatMap serializeG1 := by
    change (List.ofFn source.columns.words.commitments).flatMap serializeG1 = _
    rw [source.columns.words_commitments]
  change (⟨config.issuerKey, frameCredentialHeader config.schemaWidth config.issuerSchema,
    frameDisclosures pairs,
    ⟨config.schemaWidth, config.committedIndexes.flatMap (frameUint 2), canonical.words.commitmentBytes⟩⟩ :
      CredentialReadback) = source.row
  rw [hDisclosures, hCommitments]
  rfl

/-- Execute the ordinary envelope credential builder and its inverse from the
original row's source guards and raw bytes. -/
theorem build (source : OriginalCredentialRow config credential mapped) :
    buildEnvelopeCredential config credential mapped = some source.row ∧
      readCredentialFields (frameCredential source.row) = some source.row := by
  obtain ⟨canonical, fields, hLength⟩ := source.canonical
  rw [← fields] at hLength ⊢
  have origin := canonical.origin hLength
  exact ⟨buildEnvelopeCredential_of_origin origin, origin.readback⟩

end OriginalCredentialRow

/-- Assemble the all-credential native witness using the original raw
presentation and one independently certified source row per issuer position. -/
def fullSourceRows {context : Octets} {configs : List FullEnvelopeCredentialConfig}
    {plugins : List Octets} {input : ByteArray} {mapped : List (List Nat)}
    (presentation : PresentationReadback) (rows : List CredentialReadback)
    (contextBound : context.length < 256 ^ 4)
    (reframe : frameAnnexPresentation presentation = octets input) (size : input.size ≤ 2 ^ 22)
    (credentialCount : 1 ≤ presentation.credentials.length ∧ presentation.credentials.length ≤ 8)
    (pluginCount : presentation.plugins.length ≤ 16)
    (credentialBounds : ∀ credential ∈ presentation.credentials, credential.fitsFrame)
    (pluginBounds : ∀ plugin ∈ presentation.plugins, plugin.fitsFrame)
    (disclosureCounts : presentation.credentials.map (fun entry => entry.disclosed.length) =
      configs.map (·.disclosedIndexes.length))
    (pluginIds : presentation.plugins.map PresentationPlugin.id = plugins)
    (mappedCount : mapped.length = configs.length) (rowCount : rows.length = configs.length)
    (original : ∀ (i : Nat) config credential values row, configs[i]? = some config →
      presentation.credentials[i]? = some credential → mapped[i]? = some values → rows[i]? = some row →
      ∃ source : OriginalCredentialRow config credential values, source.row = row) :
    AcceptedFullSourceRows context configs plugins input mapped where
  presentation := presentation
  rows := rows
  contextBound := contextBound
  reframe := reframe
  size := size
  credentialCount := credentialCount
  pluginCount := pluginCount
  credentialBounds := credentialBounds
  pluginBounds := pluginBounds
  disclosureCounts := disclosureCounts
  pluginIds := pluginIds
  mappedCount := mappedCount
  rowCount := rowCount
  credentialRows i _ _ _ _ atConfig atCredential atValues atRow := by
    obtain ⟨source, hRow⟩ := original i _ _ _ _ atConfig atCredential atValues atRow
    rw [← hRow]
    exact source.canonical

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves.OriginalCredentialRow.build
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves.fullSourceRows
