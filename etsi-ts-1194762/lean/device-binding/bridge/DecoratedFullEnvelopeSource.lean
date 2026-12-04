-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DecoratedRegisteredSources
import DeviceBinding.FullEnvelopeSelected

namespace DeviceBinding.AcceptedTranscript

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

variable {limbs coreCount L : Nat}
variable {base : BbsEphRequest limbs coreCount L} {request : AnnexPresentationRequest}
variable {positions : DisclosurePositions} {raw : DecoratedRawPresentation}
variable (registration : AnnexRequestRegistration base request)
variable (retained : DecoratedBbsEphRead registration.native positions raw)

/-- Native registration with exactly the selected output's mapped values. -/
def DecoratedBbsEphRead.outputRegistration :
    AnnexRequestRegistration
      (base.withOutputDisclosures (disclosureMapFromOutput registration.native.scope.disclosureIndexes
        retained.credential.disclosed retained.values)) request :=
  registration.withOutputDisclosures _

/-- The selected canonical readback comes from the original full envelope
    and the actual mapped rows. The built credential itself certifies
    distinct disclosed indices, so the callback read follows from its row. -/
theorem DecoratedBbsEphRead.fullEnvelope_selected {configs : List FullEnvelopeCredentialConfig}
    (scope : FullEnvelopeRegisteredScope registration.native configs)
    (built : buildFullEnvelope registration.native.scope.context configs registration.native.scope.pluginIds
      raw.1.presentation raw.2 = some raw.1.envelope) :
    ∃ readback : CanonicalSelectedBbsReadback (retained.outputRegistration registration).native raw.1.envelope raw.1.presentation,
      readback.presentation = retained.readback ∧ readback.credential = retained.credential ∧
      readback.disclosures = registration.native.scope.disclosureIndexes.zip (retained.values.map fun n : Nat => (n : BLSScalar)) ∧
      scope.config.check = true := by
  let r := registration.native
  let actual := retained.outputRegistration registration
  have parsed : fullEnvelopePresentation configs r.scope.pluginIds raw.1.presentation = some retained.readback := by
    unfold fullEnvelopePresentation
    rw [scope.disclosureCounts]
    exact retained.presentationRead
  obtain ⟨output, rows, outRead, _, _, _, _, nRows, _, _, _, _, origin⟩ := buildFullEnvelope_readback built
  have same := Option.some.inj (parsed.symm.trans outRead)
  subst output
  have rowIndex : r.layout.credentialIndex < rows.length := by
    rw [nRows]
    by_contra absent
    have entry := scope.selectedAt
    rw [List.getElem?_eq_none (Nat.le_of_not_gt absent)] at entry
    cases entry
  let row := rows[r.layout.credentialIndex]
  have atRow : rows[r.layout.credentialIndex]? = some row := List.getElem?_eq_getElem rowIndex
  have selected := (origin _ _ _ _ _ scope.selectedAt retained.selectedAt retained.selectedValues atRow).1
  obtain ⟨pairs, indicesEq, _, order, _, _⟩ := selected.disclosed
  have strict : (r.scope.disclosureIndexes.map Fin.val).Pairwise (· < ·) := by
    rw [← scope.disclosed, ← indicesEq]
    exact List.pairwise_map.mpr order
  have distinct : r.scope.disclosureIndexes.Nodup :=
    (List.pairwise_map.mp strict).imp (fun lt eq => (Nat.ne_of_lt lt) (congrArg Fin.val eq))
  let registered : FullEnvelopeRegisteredScope actual.native configs :=
    ⟨scope.disclosureCounts, scope.config, scope.selectedAt, scope.width, scope.issuer, scope.schema,
      scope.disclosed, scope.committed⟩
  exact fullEnvelope_canonicalSelectedReadback actual registered built parsed retained.selectedAt
    retained.selectedValues retained.output.configuredIssuerRead
    (fun _ _ _ => disclosureMapFromOutput_of_scalar_row distinct)

/-- The source framing and actual built full envelope construct a
    successful decorated read, preserving the selected proof message
    and the original raw presentation. -/
theorem readDecoratedBbsEphOutput_of_fullEnvelopeFrames
    {configs : List FullEnvelopeCredentialConfig} {credential : PresentationCredential} {values : List Nat}
    (scope : FullEnvelopeRegisteredScope registration.native configs)
    (built : buildFullEnvelope registration.native.scope.context configs registration.native.scope.pluginIds
      raw.1.presentation raw.2 = some raw.1.envelope)
    (valuesRead : raw.2[registration.native.layout.credentialIndex]? = some values)
    (wire : CanonicalSelectedBbsReadback (registration.withOutputDisclosures
      (disclosureMapFromOutput registration.native.scope.disclosureIndexes credential.disclosed values)).native
      raw.1.envelope raw.1.presentation)
    (credentialEq : wire.credential = credential)
    (scalarEq : wire.disclosures = registration.native.scope.disclosureIndexes.zip (values.map fun n : Nat => (n : BLSScalar)))
    (frame : CanonicalSelectedEphFrame wire)
    (domain : BLSScalar)
    (generators : ((base.generators.Q1 :: List.ofFn base.generators.H).all
        (fun point => point != 0 && point != base.generators.P1)) = true ∧
      (base.generators.Q1 :: List.ofFn base.generators.H).Nodup)
    (domainRead : base.hashToScalar bbsDomainDst
      (bbsDomainPayload wire.selected.credential.issuerPk wire.selected.credential.header base.generators) = some domain) :
    ∃ read : DecoratedBbsEphRead registration.native (configs.map (·.disclosedIndexes)) raw,
      readDecoratedBbsEphOutput registration.native (configs.map (·.disclosedIndexes)) raw = some read ∧
      read.credential = credential ∧ read.values = values ∧ read.output.retained.retained.2.statement.val = frame.message := by
  let bound := registration.withOutputDisclosures
    (disclosureMapFromOutput registration.native.scope.disclosureIndexes credential.disclosed values)
  obtain ⟨output, registered, _, _, selected, _, _, _, _, _, _, _, _, _, message, _, _, _, _, _⟩ :=
    readRegisteredBbsEphOutput_of_pointFrames bound wire frame domain generators domainRead
  unfold readRegisteredBbsEphOutput at registered
  rw [bound.read] at registered
  change (readBbsEphOutput bound.native raw.1.envelope raw.1.presentation).bind
    (fun o => some (⟨bound, o⟩ : (r : AnnexRequestRegistration _ request) × BbsEphOutput r.native)) =
    some ⟨bound, output⟩ at registered
  obtain ⟨native, nativeRead, nativeEq⟩ := Option.bind_eq_some_iff.mp registered
  have same := eq_of_heq (Sigma.mk.inj (Option.some.inj nativeEq)).2
  subst native
  have selectedAt : wire.presentation.credentials[registration.native.layout.credentialIndex]? = some credential :=
    wire.credentialAt.trans (congrArg some credentialEq)
  have positions : (configs.map (·.disclosedIndexes))[registration.native.layout.credentialIndex]? =
      some (registration.native.scope.disclosureIndexes.map Fin.val) := by
    simp only [List.getElem?_map, scope.selectedAt, Option.map_some, scope.disclosed]
  have originalDisclosures := output.retained.credentialMatch.disclosed
  have sameField := congrArg (fun s : SelectedCredential => readDisclosures L s.credential.disclosed) selected
  have disclosures : output.retained.credentialMatch.disclosures =
      registration.native.scope.disclosureIndexes.zip (values.map fun n : Nat => (n : BLSScalar)) :=
    (Option.some.inj (originalDisclosures.symm.trans (sameField.trans wire.disclosed))).trans scalarEq
  let result : DecoratedBbsEphRead registration.native (configs.map (·.disclosedIndexes)) raw :=
    ⟨wire.presentation, credential, values, output, wire.presentationRead, selectedAt, positions, valuesRead,
      checkDecoratedDisclosures_of_buildFullEnvelope built, nativeRead, disclosures⟩
  exact ⟨result, result.accepted, rfl, rfl, message⟩

end DeviceBinding.AcceptedTranscript

#print axioms DeviceBinding.AcceptedTranscript.DecoratedBbsEphRead.fullEnvelope_selected

#print axioms DeviceBinding.AcceptedTranscript.readDecoratedBbsEphOutput_of_fullEnvelopeFrames
