-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import StagedEvidenceRetention

/-! The ordinary exported alist is the result of the staged computation.
Apply the fixed ep-common-fields projection to that literal alist. No
witness is chosen from the set of checked records. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves

open AcceptedTranscript SharedShaXmd Socket OracleComp
set_option maxRecDepth 10000
set_option maxHeartbeats 2600000

namespace CommonEvidence

namespace Staged

private def field (record : Value) (name : String) : Value :=
  (record.field name).getD .nil

private def row (label : String) (entry tail : Value) : Value :=
  .cons (.cons (.symbol label) entry) tail

/-- ep-common-fields on the original ordinary alist. portable is the
fixed interpretation of ep-accepted-bbs-wire-fields on that same record.
For a tagged emitter, portable can simply pick the existing :bbs row. -/
def commonFields (portable : Value → Value) (record : Value) : Value :=
  match record with
  | .cons _ _ =>
    row ":format" (.symbol ":ocmp-v1") <|
    row ":target" (field record ":target") <|
    row ":presentation" (field record ":presentation") <|
    row ":nonce" (field record ":nonce") <|
    row ":context" (field record ":context") <|
    row ":envelope" (field record ":envelope") <|
    row ":credential-index" (field record ":credential-index") <|
    row ":plugin-index" (field record ":plugin-index") <|
    row ":sha-cells" (field record ":sha-cells") <|
    row ":shake-cells" (field record ":shake-cells") <|
    row ":bbs" (portable record) <| row ":eph" (field record ":eph") .nil
  | _ => .symbol ":invalid"

theorem commonFields_target (portable : Value → Value) {record : Value} {m : ByteArray}
    (read : record.readOriginalTarget = some m) :
    (commonFields portable record).readOriginalTarget = some m := by
  obtain ⟨words, got, bytesEq⟩ := Option.map_eq_some_iff.mp read
  obtain ⟨value, picked, decoded⟩ := Option.bind_eq_some_iff.mp got
  subst m
  cases record with
  | nil | integer | symbol => contradiction
  | cons a b =>
    change (field (.cons a b) ":target").readOctets.map bytes = _
    rw [field, picked, Option.getD_some, decoded]
    rfl

/-- The output of finish contains the exact callback result. In
particular, extracting the target cannot replace the original alist. -/
theorem finish_fields {record : Value} {out : DecodedOriginalExport}
    (read : DecodedOriginalExport.read record = some out) :
    out.fields = record ∧ record.readOriginalTarget = some out.target := by
  unfold DecodedOriginalExport.read at read
  split at read
  · rename_i target h
    cases Option.some.inj read
    exact ⟨rfl, h⟩
  · contradiction

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable {limbs count L : Nat} {profile : Profile} {Nonce K : Type}
variable {base : BbsEphRequest limbs count L} {template : AnnexPresentationRequest}
variable {family : ConfiguredRawFamily base template Nonce K GT}
variable {configs : List FullEnvelopeCredentialConfig} {issuer : BlsG2}
variable {binding : family.OriginalSourceBinding (profile := profile) configs
  (primitives base family.pairing family.bp2 issuer)}
variable {pk : family.issuerModel.PK} {n : Nonce} {raw : DecoratedWire}
variable {sha : ByteArray → BindingDigest} {xof : ByteArray → Prefix128}
variable {bls : Value → Option BlsG1} {portable : Value → Value}
variable {run : StagedFullSourceProgram DecodedOriginalExport}
variable {record : Value}

/-- The representation facts about the original call. The positions
and context come from the request. The retained fields are the images of
ep-retain-read-cells on the cache supplied to the callback, with support
interpreted in source order. No coverage or replay condition appears. -/
structure Ordinary
    (family : ConfiguredRawFamily base template Nonce K GT)
    (n : Nonce) (raw : DecoratedWire) (sha : ByteArray → BindingDigest)
    (xof : ByteArray → Prefix128) (run : StagedFullSourceProgram DecodedOriginalExport)
    (record : Value) where
  target : ByteArray
  envelope : Octets
  eph : Value
  targetField : record.field ":target" = some (.ofOctets (octets target))
  presentation : record.field ":presentation" = some (.ofOctets (octets raw.1))
  nonce : record.field ":nonce" = some (.ofOctets (octets (template.atNonce (family.nonce n)).nonce))
  context : record.field ":context" = some (.ofOctets (template.atNonce (family.nonce n)).context)
  envelopeField : record.field ":envelope" = some (.ofOctets envelope)
  credential : record.field ":credential-index" =
    some (.integer (.ofNat (family.registration.atNonce (family.nonce n)).entry.credential))
  plugin : record.field ":plugin-index" = some (.integer (.ofNat base.layout.pluginIndex))
  shaCells : record.field ":sha-cells" = some (putCells
    (retainCells (run.fixedAcquire sha xof).sha (support sha xof run .sha)))
  shakeCells : record.field ":shake-cells" = some (putCells
    (retainCells (run.fixedAcquire sha xof).shake (support sha xof run .shake)))
  ephField : record.field ":eph" = some eph

omit [DecidableEq GT] in
theorem Ordinary.target_read (o : Ordinary family n raw sha xof run record) :
    record.readOriginalTarget = some o.target := by
  rw [Acl2ExportValue.readOriginalTarget, o.targetField, Option.bind_some,
    Acl2ExportValue.readOctets_ofOctets, Option.map_some, bytes_octets]

/-- Output of interpreting the local source operations of a valid
ordinary alist. The selected row is computed from the envelope build,
the EPH data reconstruct both frames, and the original target comes from
the signing-message framer. No generic exporter or output witness is an
input to the registered game. -/
structure Interpretation (bls : Value → Option BlsG1) (portable : Value → Value)
    (binding : family.OriginalSourceBinding (profile := profile) configs
      (primitives base family.pairing family.bp2 issuer))
    (o : Ordinary family n raw sha xof run record) where
  built : buildFullEnvelope base.scope.context configs base.scope.pluginIds raw.1 raw.2 = some o.envelope
  bbs : BbsFacts binding
    (Classical.choice (selection_of_build family n binding.scope (raw := raw) built)) sha
  bbsWire : bbs.component = portable record
  eph : EphFacts bls bbs xof
  ephWire : eph.component = o.eph
  signedMessage :
    let s := Classical.choice (selection_of_build family n binding.scope (raw := raw) built)
    frameDeviceMessage (annexDeviceMessageFields s.rebound.native.layout s.rebound.native.nonce
      (s.wire binding.scope).outer
      (eph.fields.val.proof RegisteredCurveSuite.eph eph.fields.property.1).frame.wire) = some o.target

variable {o : Ordinary family n raw sha xof run record}

def Interpretation.input (a : Interpretation bls portable binding o) : Input :=
  ⟨commonFields portable record, AuxiliaryLists.put a.eph.fields.val⟩

omit [DecidableEq GT] in
theorem Interpretation.target_eq (a : Interpretation bls portable binding o) :
    a.eph.fields.val.message = o.target :=
  Option.some.inj (a.eph.messageBytes.symm.trans a.signedMessage)

omit [DecidableEq GT] in
theorem Interpretation.record_eq (a : Interpretation bls portable binding o) :
    a.input = (a.eph.exported (joint sha xof run)).input := by
  let s := Classical.choice (selection_of_build family n binding.scope (raw := raw) a.built)
  have envelope : o.envelope = s.rows.envelope := Option.some.inj (a.built.symm.trans s.rows.build.2)
  let reg := family.registration.atNonce (family.nonce n)
  have ctx : (template.atNonce (family.nonce n)).context = base.scope.context := reg.context
  have cred : reg.entry.credential = base.layout.credentialIndex := reg.credential
  have target := o.targetField
  have nonce := o.nonce
  have context := o.context
  have credential : record.field ":credential-index" = some (.integer (.ofNat reg.entry.credential)) :=
    o.credential
  have env := o.envelopeField
  have eph := o.ephField
  rw [← a.target_eq] at target
  rw [ctx] at context
  rw [cred] at credential
  rw [envelope] at env
  rw [← a.ephWire] at eph
  unfold Interpretation.input commonFields
  split
  · simp only [field, target, o.presentation, nonce, context, env, credential, o.plugin,
      o.shaCells, o.shakeCells, eph, Option.getD_some, ← a.bbsWire]
    rfl
  · rename_i h
    cases record <;> first | contradiction | exact (h _ _ rfl).elim

/-- No existential export is selected. The projected ordinary alist,
with the reconstructed hint lists, passes at its own target. -/
theorem Interpretation.checked (a : Interpretation bls portable binding o)
    (registered : run.registered = true) (key : pk.wire = base.scope.issuerKey) :
    check bls binding pk n raw sha xof (run.readTarget DecodedOriginalExport.target)
      a.input = some o.target := by
  rw [a.record_eq]
  exact (a.eph.checked key _ _ (joint_extends sha xof run _ registered)).trans
    (congrArg some a.target_eq)

omit [DecidableEq GT] in
theorem Interpretation.tables (a : Interpretation bls portable binding o) :
    a.input.tables = some (joint sha xof run) := by
  rw [a.record_eq]
  exact (a.eph.exported (joint sha xof run)).tables

/-- The actual two retained tables replay the original program, even
at addresses read in a different order. -/
theorem replay_joint {A : Type} (run : StagedFullSourceProgram A) (target : A → ByteArray)
    (registered : run.registered = true) (sha : ByteArray → BindingDigest)
    (xof : ByteArray → Prefix128) :
    replayVerifierReadAlists (joint sha xof run) (run.readTarget target) =
      some (evalVerifierReads sha xof (run.readTarget target)) :=
  replayVerifierReadAlists_trace_of_extends sha xof _ _ (joint_extends sha xof run target registered)

/-- Already-tagged records need no further transformation. -/
def pickBbs (v : Value) : Value := field v ":bbs"

theorem commonFields_fixed (portable : Value → Value) (v : Value) :
    commonFields pickBbs (commonFields portable v) = commonFields portable v := by
  cases v <;> rfl

theorem checked_literal {v : Value}
    {tagged : Ordinary family n raw sha xof run (commonFields portable v)}
    (a : Interpretation bls pickBbs binding tagged)
    (registered : run.registered = true) (key : pk.wire = base.scope.issuerKey) :
    check bls binding pk n raw sha xof (run.readTarget DecodedOriginalExport.target)
      ⟨commonFields portable v, AuxiliaryLists.put a.eph.fields.val⟩ = some tagged.target := by
  have h := a.checked registered key
  unfold Interpretation.input at h
  rw [commonFields_fixed] at h
  exact h

/-- A representation of the external callback on a fixed world.
Both return shapes belong to the interface. In the successful shape
the component data refer to that callback's literal ordinary fields. -/
inductive Image (bls : Value → Option BlsG1) (portable : Value → Value)
    (binding : family.OriginalSourceBinding (profile := profile) configs
      (primitives base family.pairing family.bp2 issuer))
    (n : Nonce) (raw : DecoratedWire) (sha : ByteArray → BindingDigest)
    (xof : ByteArray → Prefix128) (run : StagedFullSourceProgram DecodedOriginalExport)
    (record : Value) where
  | invalid (shape : record = .symbol ":invalid")
  | fields (origin : Ordinary family n raw sha xof run record)
      (facts : Interpretation bls portable binding origin)

def Image.hints (image : Image bls portable binding n raw sha xof run record)
    {target : ByteArray} (read : record.readOriginalTarget = some target) :
    EphFieldExportLists BlsG1 TomSource.Point :=
  match image with
  | .invalid bad => False.elim (by rw [bad] at read; contradiction)
  | .fields _ facts => AuxiliaryLists.put facts.eph.fields.val

/-- Only the original target reader is run. Its successful result
selects the field branch and fixes the target of the independent check. -/
theorem Image.checked (image : Image bls portable binding n raw sha xof run record)
    (registered : run.registered = true) (key : pk.wire = base.scope.issuerKey)
    {target : ByteArray} (read : record.readOriginalTarget = some target) :
    let input : Input := ⟨commonFields portable record, image.hints read⟩
    input.tables = some (joint sha xof run) ∧
    check bls binding pk n raw sha xof (run.readTarget DecodedOriginalExport.target)
      input = some target := by
  cases image with
  | invalid bad => rw [bad] at read; contradiction
  | fields origin facts =>
    exact ⟨facts.tables, (facts.checked registered key).trans (origin.target_read.symm.trans read)⟩

end Staged

end CommonEvidence
end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves
