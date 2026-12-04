-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DecoratedDisclosureReader

namespace DeviceBinding.AcceptedTranscript

variable {limbs coreCount L : Nat}

theorem disclosureMapFromOutput_of_scalar_row {indices : List (Fin L)} {words : List Octets} {values : List Nat}
    {i : Fin L} {word : Octets} {scalar : BLSScalar} (distinct : indices.Nodup)
    (row : ((i, word), scalar) ∈ (indices.zip words).zip (values.map fun n : Nat => (n : BLSScalar))) :
    disclosureMapFromOutput indices words values i word = some scalar := by
  rw [List.zip_map_right] at row
  obtain ⟨⟨⟨index, rawWord⟩, value⟩, origin, same⟩ := List.mem_map.mp row
  change ((index, rawWord), (value : BLSScalar)) = ((i, word), scalar) at same
  simp only [Prod.mk.injEq] at same
  rcases same with ⟨⟨rfl, rfl⟩, rfl⟩
  exact disclosureMapFromOutput_of_row distinct origin

/-- Registration validates the request and its selected entry independently
    of the disclosure scalar callback. -/
def AnnexRequestRegistration.withOutputDisclosures {base : BbsEphRequest limbs coreCount L}
    {request : AnnexPresentationRequest} (registration : AnnexRequestRegistration base request)
    (disclosures : DisclosureScalarMap L) :
    AnnexRequestRegistration (base.withOutputDisclosures disclosures) request :=
  ⟨registration.entry, registration.widths, registration.entryAt, registration.deviceId,
    registration.credential, registration.attributeMatches, registration.params, registration.context,
    registration.pluginIds, registration.disclosureCounts, registration.issuer⟩

theorem AnnexRequestRegistration.native_withOutputDisclosures {base : BbsEphRequest limbs coreCount L}
    {request : AnnexPresentationRequest} (registration : AnnexRequestRegistration base request)
    (disclosures : DisclosureScalarMap L) :
    (registration.withOutputDisclosures disclosures).native = registration.native.withOutputDisclosures disclosures :=
  rfl

/-- The selected decorated read is exactly the original registered
    reader at the request carrying that output's disclosure scalar map. -/
theorem DecoratedBbsEphRead.registered_bytes {base : BbsEphRequest limbs coreCount L}
    {request : AnnexPresentationRequest} (registration : AnnexRequestRegistration base request)
    {positions : DisclosurePositions} {raw : DecoratedRawPresentation}
    (read : DecoratedBbsEphRead registration.native positions raw) :
    let disclosures := disclosureMapFromOutput registration.native.scope.disclosureIndexes read.credential.disclosed read.values
    let rebound := registration.withOutputDisclosures disclosures
    readRegisteredBbsEphOutput (base.withOutputDisclosures disclosures) request raw.1.envelope raw.1.presentation =
      some ⟨rebound, show BbsEphOutput rebound.native from read.output⟩ := by
  intro disclosures rebound
  have ordinary : readBbsEphOutput rebound.native raw.1.envelope raw.1.presentation =
      some (show BbsEphOutput rebound.native from read.output) := read.bytesRead
  unfold readRegisteredBbsEphOutput
  rw [rebound.read]
  change (readBbsEphOutput rebound.native raw.1.envelope raw.1.presentation).bind
    (fun output => some (⟨rebound, output⟩ :
      (r : AnnexRequestRegistration (base.withOutputDisclosures disclosures) request) × BbsEphOutput r.native)) = _
  simp only [ordinary]
  rfl

/-- The source-direction row and byte witnesses suffice for success of
    the executable decorated reader. -/
theorem DecoratedBbsEphRead.accepted {r : BbsEphRequest limbs coreCount L}
    {positions : DisclosurePositions} {raw : DecoratedRawPresentation}
    (read : DecoratedBbsEphRead r positions raw) :
    readDecoratedBbsEphOutput r positions raw = some read := by
  cases read with
  | mk presentation credential values output hPresentation hSelected hPosition hValues hRows hRead hScalars =>
    simp only [readDecoratedBbsEphOutput, hRows, hPosition, dite_true]
    split
    next absent => rw [hPresentation] at absent; cases absent
    next parsed parsedEq =>
      have same := Option.some.inj (hPresentation.symm.trans parsedEq)
      subst parsed
      split
      next absent => rw [hSelected] at absent; cases absent
      next selected selectedEq =>
        have same := Option.some.inj (hSelected.symm.trans selectedEq)
        subst selected
        split
        next absent => rw [hValues] at absent; cases absent
        next row rowEq =>
          have same := Option.some.inj (hValues.symm.trans rowEq)
          subst row
          split
          next absent => rw [hRead] at absent; cases absent
          next decoded decodedEq =>
            have same := Option.some.inj (hRead.symm.trans decodedEq)
            subst decoded
            simp only [hScalars, dite_true]

end DeviceBinding.AcceptedTranscript

#print axioms DeviceBinding.AcceptedTranscript.disclosureMapFromOutput_of_scalar_row
#print axioms DeviceBinding.AcceptedTranscript.DecoratedBbsEphRead.registered_bytes
#print axioms DeviceBinding.AcceptedTranscript.DecoratedBbsEphRead.accepted
