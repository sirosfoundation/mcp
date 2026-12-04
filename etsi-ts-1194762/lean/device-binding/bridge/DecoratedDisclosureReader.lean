-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import ProvisionedRetainedSourceRead

namespace DeviceBinding.AcceptedTranscript

/-- All credentials' configured signed OCTETS positions, in presentation order. -/
abbrev DisclosurePositions := List (List Nat)

abbrev DecoratedRawPresentation := BbsEphRawPresentation × List (List Nat)

private def disclosureFieldFromRows (schemaWidth : Nat) (positions values : List Nat) : Option Octets :=
  if positions.length = values.length ∧ (positions.zip values).all
      (fun p => decide (p.1 < schemaWidth ∧ p.2 < blsOrder)) then
    some ((positions.zip values).flatMap (fun p => frameUint 2 p.1 ++ frameUint 32 p.2))
  else none

private def checkDecoratedDisclosureFields : List Octets → DisclosurePositions → List (List Nat) → Bool
  | [], [], [] => true
  | credential :: credentials, positions :: rest, values :: rows =>
    match readCredentialFields credential with
    | none => false
    | some field =>
      decide (disclosureFieldFromRows field.core.schemaWidth positions values = some field.disclosed) &&
        checkDecoratedDisclosureFields credentials rest rows
  | _, _, _ => false

/-- Reject any absent, extra, malformed or mismatched scalar row in the
    original envelope, including rows of credentials outside the selected check. -/
def checkDecoratedDisclosures (positions : DisclosurePositions) (raw : DecoratedRawPresentation) : Bool :=
  match readEnvelope raw.1.envelope with
  | none => false
  | some envelope => checkDecoratedDisclosureFields envelope.credentials positions raw.2

/-- The selected per-output callback indexes only the supplied signed
    position and its exact original OCTETS word. -/
def disclosureMapFromOutput {L : Nat} (indices : List (Fin L)) (words : List Octets)
    (values : List Nat) : DisclosureScalarMap L :=
  fun i word => ((indices.zip words).zip values).findSome? (fun row =>
    if row.1 = (i, word) then some (row.2 : BLSScalar) else none)

/-- A row at a registered position with a unique signed index is
    read with its original OCTETS and the corresponding scalar reply. -/
theorem disclosureMapFromOutput_of_row {L : Nat} {indices : List (Fin L)} {words : List Octets}
    {values : List Nat} {i : Fin L} {word : Octets} {value : Nat}
    (ordered : indices.Nodup) (row : ((i, word), value) ∈ (indices.zip words).zip values) :
    disclosureMapFromOutput indices words values i word = some (value : BLSScalar) := by
  induction indices generalizing words values with
  | nil => simp at row
  | cons a indices ih =>
    cases words with
    | nil => simp at row
    | cons b words =>
      cases values with
      | nil => simp at row
      | cons c values =>
        simp only [List.zip_cons_cons, List.mem_cons] at row
        rcases row with first | tail
        · simp only [Prod.mk.injEq] at first
          rcases first with ⟨⟨rfl, rfl⟩, rfl⟩
          simp [disclosureMapFromOutput]
        · obtain ⟨distinct, rest⟩ := List.nodup_cons.mp ordered
          have inTail : i ∈ indices := (List.of_mem_zip (List.of_mem_zip tail).1).1
          have other : (a, b) ≠ (i, word) := by
            intro equal
            have atHead : a = i := congrArg Prod.fst equal
            exact distinct (atHead.symm ▸ inTail)
          simpa [disclosureMapFromOutput, other] using ih rest tail

/-- Install the selected callback in a request for the current output. -/
def BbsEphRequest.withOutputDisclosures {limbs coreCount L : Nat} (r : BbsEphRequest limbs coreCount L)
    (disclosures : DisclosureScalarMap L) : BbsEphRequest limbs coreCount L :=
  { r with disclosures }

variable {limbs coreCount L : Nat}

/-- The decorator reads the original OCTETS in presentation order. A
    malformed presentation produces an empty query plan and still fails
    the registered reader. -/
def disclosureOctetsPlan (r : BbsEphRequest limbs coreCount L) (raw : BbsEphRawPresentation) : List (List ByteArray) :=
  match readAnnexPresentation r.scope.disclosureCounts r.scope.pluginIds raw.presentation with
  | none => []
  | some presentation => presentation.credentials.map (fun credential => credential.disclosed.map bytes)

theorem disclosureOctetsPlan_count (r : BbsEphRequest limbs coreCount L) (raw : BbsEphRawPresentation) :
    ((disclosureOctetsPlan r raw).map List.length).sum ≤ r.scope.disclosureCounts.sum := by
  unfold disclosureOctetsPlan
  split
  · simp
  next presentation h =>
    rw [List.map_map]
    change ((presentation.credentials.map fun credential => (credential.disclosed.map bytes).length).sum) ≤ _
    simp only [List.length_map]
    exact (congrArg List.sum (readAnnexPresentation_exact h).1).le

/-- A successful decorated read carries the ordinary registered output
    with only its disclosure mapping dependent on this output's replies. -/
structure DecoratedBbsEphRead (r : BbsEphRequest limbs coreCount L)
    (positions : DisclosurePositions) (raw : DecoratedRawPresentation) where
  readback : PresentationReadback
  credential : PresentationCredential
  values : List Nat
  output : BbsEphOutput (r.withOutputDisclosures
    (disclosureMapFromOutput r.scope.disclosureIndexes credential.disclosed values))
  presentationRead : readAnnexPresentation r.scope.disclosureCounts r.scope.pluginIds raw.1.presentation = some readback
  selectedAt : readback.credentials[r.layout.credentialIndex]? = some credential
  selectedPositions : positions[r.layout.credentialIndex]? = some (r.scope.disclosureIndexes.map Fin.val)
  selectedValues : raw.2[r.layout.credentialIndex]? = some values
  envelopeRows : checkDecoratedDisclosures positions raw = true
  bytesRead : readBbsEphOutput
    (r.withOutputDisclosures (disclosureMapFromOutput r.scope.disclosureIndexes credential.disclosed values))
    raw.1.envelope raw.1.presentation = some output
  selectedScalars : output.retained.credentialMatch.disclosures =
    r.scope.disclosureIndexes.zip (values.map fun x => (x : BLSScalar))

/-- Execute the ordinary raw reader with the checked selected row.
    The actual wallet envelope is checked and passed through. -/
def readDecoratedBbsEphOutput (r : BbsEphRequest limbs coreCount L) (positions : DisclosurePositions)
    (raw : DecoratedRawPresentation) : Option (DecoratedBbsEphRead r positions raw) := do
  if hRows : checkDecoratedDisclosures positions raw = true then
    if hPositions : positions[r.layout.credentialIndex]? = some (r.scope.disclosureIndexes.map Fin.val) then
      match hp : readAnnexPresentation r.scope.disclosureCounts r.scope.pluginIds raw.1.presentation with
      | none => none
      | some readback =>
        match hc : readback.credentials[r.layout.credentialIndex]? with
        | none => none
        | some credential =>
          match hv : raw.2[r.layout.credentialIndex]? with
          | none => none
          | some values =>
            let request := r.withOutputDisclosures
              (disclosureMapFromOutput r.scope.disclosureIndexes credential.disclosed values)
            match hRead : readBbsEphOutput request raw.1.envelope raw.1.presentation with
            | none => none
            | some out =>
              if hValues : out.retained.credentialMatch.disclosures =
                  r.scope.disclosureIndexes.zip (values.map fun x => (x : BLSScalar)) then
                some ⟨readback, credential, values, out, hp, hc, hPositions, hv, hRows, hRead, hValues⟩
              else none
    else none
  else none

/-- Use the actual registered request and its sampled nonce before invoking
    the per-output disclosure-aware retained reader. -/
def readDecoratedRegisteredBbsEphOutput (base : BbsEphRequest limbs coreCount L)
    (request : AnnexPresentationRequest) (positions : DisclosurePositions) (raw : DecoratedRawPresentation) :
    Option ((registration : AnnexRequestRegistration base request) × DecoratedBbsEphRead registration.native positions raw) := do
  let registration ← registerAnnexRequest base request
  let output ← readDecoratedBbsEphOutput registration.native positions raw
  pure ⟨registration, output⟩

private theorem readBbsEphOutput_bytes {r : BbsEphRequest limbs coreCount L}
    {envelope : Octets} {presentation : ByteArray} {out : BbsEphOutput r}
    (read : readBbsEphOutput r envelope presentation = some out) :
    out.envelope = envelope ∧ out.presentation = presentation := by
  unfold readBbsEphOutput at read
  split at read
  · contradiction
  · split at read
    · contradiction
    · split at read
      · cases read
        exact ⟨rfl, rfl⟩
      · contradiction

/-- The selected BBS statement uses the decorated row at the original
    signed positions. The envelope and presentation are the same bytes
    consumed by the ordinary typed reader. -/
theorem DecoratedBbsEphRead.original_bytes_and_disclosures {r : BbsEphRequest limbs coreCount L}
    {positions : DisclosurePositions} {raw : DecoratedRawPresentation}
    (read : DecoratedBbsEphRead r positions raw) :
    read.output.envelope = raw.1.envelope ∧ read.output.presentation = raw.1.presentation ∧
    read.output.bbs.statement.disclosed = (List.ofFn fun i : Fin L =>
      (((r.scope.disclosureIndexes.zip (read.values.map fun x => (x : BLSScalar))).find?
        (fun entry => entry.1 == i)).map Prod.snd)) := by
  have ⟨envelope, presentation⟩ := readBbsEphOutput_bytes read.bytesRead
  have ⟨_, _, _, _, _, _, _, _, _, disclosed, _, _⟩ :=
    readBbsVerifierInput_original read.output.bbsRead
  rw [read.selectedScalars] at disclosed
  exact ⟨envelope, presentation, disclosed⟩

end DeviceBinding.AcceptedTranscript

#print axioms DeviceBinding.AcceptedTranscript.disclosureMapFromOutput_of_row
#print axioms DeviceBinding.AcceptedTranscript.DecoratedBbsEphRead.original_bytes_and_disclosures
