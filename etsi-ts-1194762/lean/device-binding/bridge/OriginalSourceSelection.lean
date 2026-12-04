-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AcceptedFullOperands
import DeviceBinding.FixedBbsSource
import DeviceBinding.OriginalLimbCommitments

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket Star CanonicalFourSlot AcceptedTranscript

set_option maxRecDepth 10000
set_option maxHeartbeats 1300000

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {Nonce K PairingTarget : Type}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget]
variable (family : ConfiguredRawFamily base template Nonce K PairingTarget)
variable (configs : List FullEnvelopeCredentialConfig)

def originalSourceEnvelope (base : BbsEphRequest limbs coreCount L)
    (configs : List FullEnvelopeCredentialConfig) : DecoratedEnvelope :=
  fun wire => buildFullEnvelope base.scope.context configs base.scope.pluginIds wire.1 wire.2

/-- The selected source position and scalar row of the original accepted
    parse, before obtaining any native accepted result. -/
structure OriginalSourceSelection (family : ConfiguredRawFamily base template Nonce K PairingTarget)
    (configs : List FullEnvelopeCredentialConfig) (n : Nonce) (raw : DecoratedWire) where
  rows : AcceptedFullSourceRows base.scope.context configs base.scope.pluginIds raw.1 raw.2
  credential : PresentationCredential
  values : List Nat
  selectedAt : rows.presentation.credentials[base.layout.credentialIndex]? = some credential
  valuesAt : raw.2[base.layout.credentialIndex]? = some values

variable {family configs} {n : Nonce} {raw : DecoratedWire}

def OriginalSourceSelection.rebound (s : family.OriginalSourceSelection configs n raw) :=
  (family.registration.atNonce (family.nonce n)).withOutputDisclosures
    (disclosureMapFromOutput base.scope.disclosureIndexes s.credential.disclosed s.values)

def sourceScopeForNonce (scope : FullEnvelopeRegisteredScope base configs)
    (family : ConfiguredRawFamily base template Nonce K PairingTarget) (n : Nonce) :
    FullEnvelopeRegisteredScope (family.registration.atNonce (family.nonce n)).native configs :=
  ⟨scope.disclosureCounts, scope.config, scope.selectedAt, scope.width, scope.issuer, scope.schema,
    scope.disclosed, scope.committed⟩

private theorem OriginalSourceSelection.canonical (s : family.OriginalSourceSelection configs n raw)
    (scope : FullEnvelopeRegisteredScope base configs) :
    let env := originalSourceEnvelope base configs
    env raw = some (supplyEnvelope env raw).1.envelope ∧
      ∃ readback : CanonicalSelectedBbsReadback s.rebound.native (supplyEnvelope env raw).1.envelope raw.1,
        readback.presentation = s.rows.presentation ∧ readback.credential = s.credential ∧
        readback.disclosures = base.scope.disclosureIndexes.zip (s.values.map fun x : Nat => (x : BLSScalar)) ∧
        scope.config.check = true :=
  s.rows.selected_forRaw (family.registration.atNonce (family.nonce n))
    (sourceScopeForNonce scope family n) s.selectedAt s.valuesAt (family.fallback n).configuredIssuerRead

noncomputable def OriginalSourceSelection.wire (s : family.OriginalSourceSelection configs n raw)
    (scope : FullEnvelopeRegisteredScope base configs) :
    CanonicalSelectedBbsReadback s.rebound.native
      (supplyEnvelope (originalSourceEnvelope base configs) raw).1.envelope raw.1 :=
  Classical.choose (s.canonical scope).2

theorem OriginalSourceSelection.built (s : family.OriginalSourceSelection configs n raw)
    (scope : FullEnvelopeRegisteredScope base configs) :
    let env := originalSourceEnvelope base configs
    env raw = some (supplyEnvelope env raw).1.envelope :=
  (s.canonical scope).1

theorem OriginalSourceSelection.wire_fields (s : family.OriginalSourceSelection configs n raw)
    (scope : FullEnvelopeRegisteredScope base configs) :
    (s.wire scope).presentation = s.rows.presentation ∧ (s.wire scope).credential = s.credential ∧
      (s.wire scope).disclosures = base.scope.disclosureIndexes.zip (s.values.map fun x : Nat => (x : BLSScalar)) ∧
      scope.config.check = true :=
  Classical.choose_spec (s.canonical scope).2

/-- The selected width is a consequence of the exact source credential
    row and fixed registration. -/
theorem OriginalSourceSelection.wire_width (s : family.OriginalSourceSelection configs n raw)
    (scope : FullEnvelopeRegisteredScope base configs) :
    (s.wire scope).selected.credential.core.schemaWidth = L := by
  obtain ⟨parsed, rows, read, _, _, _, _, rowCount, _, _, _, _, origin⟩ := buildFullEnvelope_readback (context := base.scope.context)
    (configs := configs) (pluginIds := base.scope.pluginIds) (presentation := raw.1) (mapped := raw.2) (s.built scope)
  have parsedEq := Option.some.inj (read.symm.trans s.rows.build.1)
  subst parsed
  have i : base.layout.credentialIndex < configs.length := by
    by_contra absent
    have selected := scope.selectedAt
    rw [List.getElem?_eq_none (Nat.le_of_not_gt absent)] at selected
    cases selected
  have rowIndex : base.layout.credentialIndex < rows.length := rowCount ▸ i
  let row := rows[base.layout.credentialIndex]
  have atRow : rows[base.layout.credentialIndex]? = some row := List.getElem?_eq_getElem rowIndex
  obtain ⟨origin, selected⟩ := origin _ _ _ _ _ scope.selectedAt s.selectedAt s.valuesAt atRow
  have same := Option.some.inj ((s.wire scope).selectionRead.symm.trans selected)
  exact (congrArg (fun c : SelectedCredential => c.credential.core.schemaWidth) same).trans
    (origin.width.trans scope.width)

theorem configuredIssuer_of_sourceWire (family : ConfiguredRawFamily base template Nonce K PairingTarget)
    (n : Nonce) (pk : family.issuerModel.PK) (sameWire : pk.wire = base.scope.issuerKey) :
    (family.fallback n).configuredPublicKey family.bp2 = pk := by
  have read := pk.read_wire
  rw [sameWire] at read
  have point : base.issuer = pk.point := Option.some.inj ((family.fallback n).configuredIssuerRead.symm.trans read)
  exact ConfiguredBbsPublicKey.eq_iff_point.mpr point

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.OriginalSourceSelection.wire_width
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.configuredIssuer_of_sourceWire
