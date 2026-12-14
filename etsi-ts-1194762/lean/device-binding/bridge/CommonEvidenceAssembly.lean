-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import CheckedSchemaSourceAuthentication

/-! Single-enrollment export assembly. The table and outer fields are
determined by the actual query trace, presentation and selection. The
portable CD5 component and interpreted EPH operands still require a
correspondence with the source implementation. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves

open AcceptedTranscript SharedShaXmd Socket OracleComp
set_option maxRecDepth 10000
set_option maxHeartbeats 2600000

namespace CommonEvidence

def putCells : VerifierReplyAlist → Value
  | [] => .nil
  | (key, reply) :: rows =>
    .cons (.cons (.ofOctets key) (.ofOctets reply)) (putCells rows)

theorem readCells_putCells (rows : VerifierReplyAlist) :
    readCells (putCells rows) = some rows := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    cases row
    simp [putCells, readCells, Acl2ExportValue.readOctets_ofOctets, ih]

private theorem lookup_agrees (rows : VerifierReplyAlist) (key reply : Octets)
    (found : (key,reply) ∈ rows) (agrees : ∀ w, (key,w) ∈ rows → w = reply) :
    rows.lookup key = some reply := by
  induction rows with
  | nil => simp at found
  | cons row tail ih =>
    rcases row with ⟨k,w⟩
    by_cases same : key = k
    · subst k
      rw [List.lookup_cons, beq_self_eq_true, agrees w List.mem_cons_self]
    · rw [List.lookup_cons]
      simp only [beq_eq_false_iff_ne.mpr same]
      rcases List.mem_cons.mp found with eq | tailFound
      · exact (same (congrArg Prod.fst eq)).elim
      · exact ih tailFound (fun w h => agrees w (List.mem_cons_of_mem _ h))

private theorem repliesMatch_of_lookup {joint trace : VerifierReplyAlist}
    (preserved : ∀ key reply, trace.lookup key = some reply → joint.lookup key = some reply)
    (f : Octets → Octets) (agree : ∀ row ∈ trace, row.2 = f row.1) :
    repliesMatch joint trace = true := by
  apply List.all_eq_true.mpr
  rintro ⟨key, reply⟩ seen
  exact decide_eq_true (preserved key reply (lookup_agrees trace key reply seen
    (fun w h => (agree (key,w) h).trans (agree (key,reply) seen).symm)))

private def row (label : String) (entry tail : Value) : Value :=
  .cons (.cons (.symbol label) entry) tail

open RecordedEphRows.OriginalAcl2

/-- The twelve outer fields of ACL2 ep-common-fields in the original order.
The two inner alists may contain fields unused by this reader. -/
structure Export where
  target : ByteArray
  presentation : ByteArray
  nonce : ByteArray
  context : Octets
  envelope : Octets
  credential : Nat
  plugin : Nat
  joint : VerifierReadAlists
  bbs : Value
  eph : Value
  lists : EphFieldExportLists BlsG1 TomSource.Point

def Export.input (e : Export) : Input :=
  ⟨row ":format" (.symbol ":ocmp-v1") <|
   row ":target" (.ofOctets (octets e.target)) <|
   row ":presentation" (.ofOctets (octets e.presentation)) <|
   row ":nonce" (.ofOctets (octets e.nonce)) <|
   row ":context" (.ofOctets e.context) <|
   row ":envelope" (.ofOctets e.envelope) <|
   row ":credential-index" (.integer (.ofNat e.credential)) <|
   row ":plugin-index" (.integer (.ofNat e.plugin)) <|
   row ":sha-cells" (putCells e.joint.sha) <|
   row ":shake-cells" (putCells e.joint.shake) <|
   row ":bbs" e.bbs <| row ":eph" e.eph .nil, e.lists⟩

theorem Export.target_read (e : Export) :
    e.input.record.readOriginalTarget = some e.target := by
  change ((Acl2ExportValue.ofOctets (octets e.target)).readOctets).map bytes = _
  rw [Acl2ExportValue.readOctets_ofOctets, Option.map_some, bytes_octets]

theorem Export.tables (e : Export) : e.input.tables = some e.joint := by
  change (do return VerifierReadAlists.mk (← readCells (putCells e.joint.sha)) (← readCells (putCells e.joint.shake))) = _
  rw [readCells_putCells, readCells_putCells]
  rfl

/-- An exact trace or a longer joint alist with the same first replies
suffices. Repeated addresses are handled by agreement of the real trace. -/
theorem Export.covers (e : Export) {A : Type} (P : OracleComp VerifierReads A)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (preserved : e.joint.Extends (verifierReadAlists (verifierReadTrace sha shake P))) :
    e.input.covers (verifierReadAlists (verifierReadTrace sha shake P)) = true := by
  obtain ⟨shaRows, shakeRows⟩ := verifierReadAlists_agree sha shake P
  unfold Input.covers
  rw [e.tables]
  exact Bool.and_eq_true_iff.mpr ⟨repliesMatch_of_lookup preserved.1
    (fun key => (be 32 (sha ⟨key.toArray⟩).val).data.toList) shaRows,
    repliesMatch_of_lookup preserved.2
    (fun key => (be 16 (shake ⟨key.toArray⟩).val).data.toList.reverse) shakeRows⟩

/-- The intermediate EPH row interpretation permits the BLS identity. -/
structure EphRows (bls : Value → Option BlsG1) (eph : Value) (limbs reps : Nat) where
  put : BlsG1 → Value
  inverse : ∀ p, bls (put p) = some p
  columns : Columns
  link : eph.field ":link" = (columns.put put).field ":link"
  transfer : eph.field ":transfer" = (columns.put put).field ":transfer"
  curve : eph.field ":curve" = (columns.put put).field ":curve"
  rounds : eph.field ":sm" = (columns.put put).field ":sm"
  operands : EphSourceComparisons BlsG1 TomSource.Point limbs reps
  indexed : columns.comparisons.read limbs reps = some operands

def bbsComponent (bbs : Value) : Value := row ":bbs" bbs .nil

variable {bls : Value → Option BlsG1} {limbs reps count L disclosed : Nat}

theorem Export.decoded (e : Export)
    (b : OriginalAcl2Bbs.Decoded L disclosed count)
    (bbsRead : OriginalAcl2Bbs.read L disclosed count (bbsComponent e.bbs) = some b)
    (rows : EphRows bls e.eph limbs reps)
    {wire params inner root : Octets}
    (hw : e.eph.field ":wire" = some (.ofOctets wire))
    (hp : e.eph.field ":params" = some (.ofOctets params))
    (hi : e.eph.field ":inner-sha" = some (.ofOctets inner))
    (hr : e.eph.field ":root" = some (.ofOctets root)) :
    read bls L disclosed count limbs reps e.input.record =
      some ⟨⟨e.presentation, e.nonce, e.context, e.envelope, e.credential, e.plugin,
        putCells e.joint.sha, putCells e.joint.shake, b, wire, params, inner, root,
        rows.operands⟩, e.target⟩ := by
  have bbsRead' : OriginalAcl2Bbs.read L disclosed count e.input.record = some b := bbsRead
  have eph : e.input.record.field ":eph" = some e.eph := rfl
  have eq := (readComparisons_original rows.inverse eph rows.columns limbs reps
    rows.link rows.transfer rows.curve rows.rounds).trans rows.indexed
  have format : e.input.record.field ":format" = some (.symbol ":ocmp-v1") := rfl
  have pres : e.input.record.field ":presentation" = some (.ofOctets (octets e.presentation)) := rfl
  have nonce : e.input.record.field ":nonce" = some (.ofOctets (octets e.nonce)) := rfl
  have ctx : e.input.record.field ":context" = some (.ofOctets e.context) := rfl
  have env : e.input.record.field ":envelope" = some (.ofOctets e.envelope) := rfl
  have cred : e.input.record.field ":credential-index" = some (.integer (.ofNat e.credential)) := rfl
  have plugin : e.input.record.field ":plugin-index" = some (.integer (.ofNat e.plugin)) := rfl
  have sha : e.input.record.field ":sha-cells" = some (putCells e.joint.sha) := rfl
  have shake : e.input.record.field ":shake-cells" = some (putCells e.joint.shake) := rfl
  simp only [read, e.target_read, readRest, octetField, format, pres, nonce, ctx, env,
    cred, plugin, sha, shake, bbsRead', eph, hw, hp, hi, hr, eq, Option.bind_some,
    Acl2ExportValue.readOctets_ofOctets, bytes_octets, nat, Option.map_some, pure, Option.bind_eq_bind]

/- The component decoder keeps its vector and nonce readers private.
The following local equations are definitionally those reads. -/
namespace AuxiliaryLists

private def vector {A : Type} (n : Nat) (xs : List A) : Option (Fin n → A) :=
  if h : xs.length = n then some (fun i => xs[i.val]'(h ▸ i.isLt)) else none

private theorem read_vector {A : Type} {n : Nat} (f : Fin n → A) :
    vector n (List.ofFn f) = some f := by
  rw [vector, dite_eq_left List.length_ofFn]
  congr 1
  funext i
  simp

private theorem read_map {A B : Type} (read : B → Option A) (put : A → B)
    (inverse : ∀ a, read (put a) = some a) (xs : List A) :
    (xs.map put).mapM read = some xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons, List.mapM_cons, inverse, ih]
    rfl

variable {Bls Tom : Type}

def pointLists (p : RetainedEphPointRows Bls Tom limbs reps) : EphPointExportLists Bls Tom :=
  ⟨List.ofFn p.blsCommitment, List.ofFn p.tomCommitment, p.generators,
    List.ofFn p.transfer, List.ofFn p.curve, List.ofFn p.link, (List.ofFn p.sm).map List.ofFn⟩

theorem read_points (p : RetainedEphPointRows Bls Tom limbs reps) :
    (pointLists p).indexed limbs reps = some p := by
  exact Option.bind_eq_some_iff.mpr ⟨_, read_vector p.blsCommitment,
    Option.bind_eq_some_iff.mpr ⟨_, read_vector p.tomCommitment,
    Option.bind_eq_some_iff.mpr ⟨_, read_vector p.transfer,
    Option.bind_eq_some_iff.mpr ⟨_, read_vector p.curve,
    Option.bind_eq_some_iff.mpr ⟨_, read_vector p.link,
    Option.bind_eq_some_iff.mpr ⟨_, read_map (vector 14) List.ofFn read_vector (List.ofFn p.sm),
    Option.bind_eq_some_iff.mpr ⟨_, read_vector p.sm, rfl⟩⟩⟩⟩⟩⟩⟩

private abbrev Round := Nat × (Fin 2 → Nat) × (Fin 12 → Nat)

private def putRound (r : Round) := (r.1, List.ofFn r.2.1, List.ofFn r.2.2)

private def readRound (r : Nat × List Nat × List Nat) : Option Round := do
  let blind ← vector 2 r.2.1
  let pa ← vector 12 r.2.2
  pure (r.1, blind, pa)

private theorem read_round (r : Round) : readRound (putRound r) = some r := by
  simp only [readRound, putRound, read_vector, Option.bind_eq_bind, Option.bind_some]
  rfl

private def rounds (r : EphExportResponses limbs reps) (i : SMRound) : Round :=
  (r.roundScalar i, r.roundBlind i, r.roundPA i)

def responseLists (r : EphExportResponses limbs reps) : EphResponseExportLists :=
  ⟨List.ofFn r.transfer, List.ofFn r.onCurve, List.ofFn r.link, (List.ofFn (rounds r)).map putRound⟩

theorem read_responses (r : EphExportResponses limbs reps) :
    (responseLists r).indexed limbs reps = some r := by
  exact Option.bind_eq_some_iff.mpr ⟨_, read_vector r.transfer,
    Option.bind_eq_some_iff.mpr ⟨_, read_vector r.onCurve,
    Option.bind_eq_some_iff.mpr ⟨_, read_vector r.link,
    Option.bind_eq_some_iff.mpr ⟨_, read_map readRound putRound read_round (List.ofFn (rounds r)),
    Option.bind_eq_some_iff.mpr ⟨_, read_vector (rounds r), rfl⟩⟩⟩⟩⟩

variable {cfg : TransferConfig}

theorem read_bounded (r : EphExportResponses limbs cfg.reps) (h : r.Bounded cfg) :
    (responseLists r).boundedIndexed limbs cfg = some ⟨r,h⟩ := by
  unfold EphResponseExportLists.boundedIndexed
  rw [read_responses, Option.bind_eq_bind, Option.bind_some]
  rw [dite_eq_left ⟨h.transferZ, h.transferBls, h.transferTom, h.onCurve, h.link, h.roundScalar,
    h.roundBlind, h.roundPA⟩]

private def checkedNonce (pair : Nat × Nat) : Option SourceEphNoncePoint :=
  if h : pair.1 < tomOrder ∧ pair.2 < tomOrder ∧
    ((pair.2 : Int)^2) % (tomOrder : Int) =
      ((pair.1 : Int)^3 - 3*pair.1 + (p256BInteger : Int)) % (tomOrder : Int) then
    some ⟨⟨pair.1, h.1⟩, ⟨pair.2, h.2.1⟩, h.2.2⟩
  else none

private theorem read_nonce (p : SourceEphNoncePoint) :
    checkedNonce (p.x.val, p.y.val) = some p := by
  rw [checkedNonce, dite_eq_left ⟨p.x.isLt, p.y.isLt, p.curve⟩]

def put (f : EphFieldExport Bls Tom limbs reps) : EphFieldExportLists Bls Tom :=
  ⟨f.holderNonce, (f.nonce.x.val, f.nonce.y.val), pointLists f.points, responseLists f.responses,
    f.message, f.verifierNonce, f.innerSha, f.root, f.representative, f.sigR, f.hPoint,
    List.ofFn f.challenges.transfer, f.challenges.curve, f.challenges.link,
    List.ofFn f.challenges.smBit, List.ofFn f.challenges.smPA, List.ofFn f.smScale⟩

/-- Supply the exact field lists in source order without a further read
hypothesis. This includes every nested round and the P-256 nonce. -/
theorem read_put (f : EphFieldExport Bls Tom limbs cfg.reps)
    (bounded : f.responses.Bounded cfg) (holder : f.holderNonce.length = 32) :
    (put f).read limbs cfg = some ⟨f, bounded, holder⟩ := by
  refine Option.bind_eq_some_iff.mpr ⟨_, read_nonce f.nonce,
    Option.bind_eq_some_iff.mpr ⟨_, read_points f.points,
    Option.bind_eq_some_iff.mpr ⟨_, read_bounded f.responses bounded,
    Option.bind_eq_some_iff.mpr ⟨_, read_vector f.challenges.transfer,
    Option.bind_eq_some_iff.mpr ⟨_, read_vector f.challenges.smBit,
    Option.bind_eq_some_iff.mpr ⟨_, read_vector f.challenges.smPA,
    Option.bind_eq_some_iff.mpr ⟨_, read_vector f.smScale, ?_⟩⟩⟩⟩⟩⟩⟩
  dsimp only
  rw [dite_eq_left (show (put f).holderNonce.length = 32 from holder)]
  rfl

end AuxiliaryLists

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable {profile : Profile} {Nonce K : Type}
variable {base : BbsEphRequest limbs count L} {template : AnnexPresentationRequest}
variable {family : ConfiguredRawFamily base template Nonce K GT}
variable {configs : List FullEnvelopeCredentialConfig} {issuer : BlsG2}
variable {binding : family.OriginalSourceBinding (profile := profile) configs
  (primitives base family.pairing family.bp2 issuer)}
variable {pk : family.issuerModel.PK} {n : Nonce} {raw : DecoratedWire}
variable {table : ByteArray → BindingDigest} {shake : ByteArray → Prefix128}

omit [DecidableEq GT] in
theorem selected_values_bound (s : family.OriginalSourceSelection configs n raw)
    (scope : FullEnvelopeRegisteredScope base configs) :
    s.values.all (fun x => decide (x < blsOrder)) = true := by
  have i : base.layout.credentialIndex < s.rows.rows.length := by
    rw [s.rows.rowCount]
    by_contra absent
    have selected := scope.selectedAt
    rw [List.getElem?_eq_none (Nat.le_of_not_gt absent)] at selected
    cases selected
  obtain ⟨canonical, _, _⟩ := s.rows.credentialRows _ _ _ _ _ scope.selectedAt
    s.selectedAt s.valuesAt (List.getElem?_eq_getElem i)
  apply List.all_eq_true.mpr
  intro x hx
  rw [← canonical.disclosedValues] at hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  exact decide_eq_true p.2.val_lt

/-- Source data visible in the selected portable BBS component. The
readback checks the CD5 widths, admissibility, reframe, ordered indexes
and canonical issuer key independently of the group equations. -/
structure BbsFacts
    (binding : family.OriginalSourceBinding (profile := profile) configs
      (primitives base family.pairing family.bp2 issuer))
    (s : family.OriginalSourceSelection configs n raw)
    (table : ByteArray → BindingDigest) where
  component : Value
  b : OriginalAcl2Bbs.Decoded L s.credential.disclosed.length count
  read : OriginalAcl2Bbs.read L s.credential.disclosed.length count (bbsComponent component) = some b
  original : b.proofWire = (s.wire binding.scope).credential.bbsProof
  key : b.issuerWire = (s.wire binding.scope).selected.credential.issuerPk
  header : b.header = (s.wire binding.scope).selected.credential.header
  presentationHeader : b.presentationHeader =
    framePresentationHeader (octets (family.nonceBytes n)) base.scope.context
  committed : b.committedIndexes = List.ofFn base.layout.layout.indexes
  signed : b.signedIndexes = List.ofFn base.layout.layout.limbsSignedIndex
  disclosures : b.disclosures = base.scope.disclosureIndexes.zip s.values
  generators : b.generators = base.generators
  pedersen : b.pedersen = base.pedersen
  domainAddress : b.domainAddress = bbsDomainPayload b.issuerWire b.header b.generators
  domainWord : sourceFixedExpand (fun k => table (bytes k)) b.domainAddress bbsDomainDst % blsOrder = b.domain
  pairing : family.pairing b.proof.columns.abar b.issuer + family.pairing b.proof.columns.bbar (-family.bp2) = 0
  preimage : RegisteredCurveSuite.arithmetic.challengePreimage serializeG1 (b.rows.inputs 0) = b.challengeAddress
  challenge : sourceFixedExpand (fun k => table (bytes k)) b.challengeAddress bbsChallengeDst % blsOrder =
    b.proof.columns.challenge

variable {s : family.OriginalSourceSelection configs n raw}

omit [DecidableEq GT] in
theorem BbsFacts.issuer_eq (c : BbsFacts binding s table) : c.b.issuer = issuer := by
  have source : readBlsIssuerKey (bytes base.scope.issuerKey) = some base.issuer :=
    (family.fallback n).configuredIssuerRead
  have decoded := c.b.issuerRead
  rw [c.key, (s.wire binding.scope).issuer] at decoded
  have registered : issuer = base.issuer := binding.bbs.issuer_eq _ source
  exact (Option.some.inj (decoded.symm.trans source)).trans registered.symm

omit [DecidableEq GT] in
theorem BbsFacts.domain_eq (c : BbsFacts binding s table) :
    c.b.domain = (primitives base family.pairing family.bp2 issuer).suite.sourceDomain table
      issuer (frameCredentialHeader L base.scope.issuerSchema) := by
  unfold FixedSourceBbsSuite.sourceDomain
  have payload : (primitives base family.pairing family.bp2 issuer).suite.sourceDomainPayload issuer
      (frameCredentialHeader L base.scope.issuerSchema) =
      bbsDomainPayload base.scope.issuerKey (frameCredentialHeader L base.scope.issuerSchema) base.generators :=
    binding.bbs.domainPayload_eq _ _ rfl
  rw [payload, ← c.domainWord, c.domainAddress,
    c.key, (s.wire binding.scope).issuer, c.header, (s.wire binding.scope).header, c.generators]
  rfl

omit [DecidableEq GT] in
theorem BbsFacts.preimage_eq (c : BbsFacts binding s table) :
    RegisteredCurveSuite.arithmetic.challengePreimage serializeG1
      ((c.b.proof.columns.rows base.generators base.pedersen c.b.domain
        (base.scope.disclosureIndexes.zip s.values) base.layout.layout.indexes
        (framePresentationHeader (octets (family.nonceBytes n)) base.scope.context)).inputs 0) =
      c.b.challengeAddress := by
  have indexes : c.b.committedAt = base.layout.layout.indexes := by
    funext i
    unfold OriginalAcl2Bbs.Decoded.committedAt
    simp [c.committed]
  have result := c.preimage
  unfold OriginalAcl2Bbs.Decoded.rows at result
  rw [c.generators, c.pedersen, c.disclosures, indexes, c.presentationHeader] at result
  exact result

omit [DecidableEq GT] in
theorem BbsFacts.original_eq (c : BbsFacts binding s table) : c.b.proofWire = s.credential.bbsProof :=
  c.original.trans (congrArg PresentationCredential.bbsProof (s.wire_fields binding.scope).2.1)

omit [DecidableEq GT] in
/-- The selected BLS commitments come from the physical CD5 proof at the
registered signed positions. The field-list hints cannot replace them. -/
theorem BbsFacts.limbs_eq (c : BbsFacts binding s table)
    (fields : Packed base.transfer limbs) :
    let f := bindCredentialPoints fields.val base.layout.layout c.b.proof.columns binding.device.generators
    ∀ j, RegisteredCurveSuite.eph.bls.point (f.points.blsCommitment j) =
      (s.wire binding.scope).words.commitments (base.layout.layout.position j) := by
  intro f
  let b := c.b
  let projection := acceptedBbsProjection base family.pairing family.bp2 b.issuer table s.credential
    b.proof.columns b.generators b.pedersen b.domain b.disclosures b.committedAt
    b.presentationHeader b.challengeAddress (b.original.trans c.original_eq)
    (fun p hp => bne_iff_ne.mp (List.all_eq_true.mp b.proof.firstGood p hp))
    (fun p hp => bne_iff_ne.mp (List.all_eq_true.mp b.proof.commitmentsGood p hp))
    (fun x hx => of_decide_eq_true (List.all_eq_true.mp b.proof.responsesGood x hx))
    (fun x hx => of_decide_eq_true (List.all_eq_true.mp b.proof.openingsGood x hx))
    (fun x hx => of_decide_eq_true (List.all_eq_true.mp b.disclosureRange x hx))
    c.pairing c.preimage c.challenge
  have ordered := ((sourceScopeForNonce binding.scope family n).indexShape (s.wire_fields binding.scope).2.2.2).1
  exact projection.limb_points (s.wire binding.scope) (s.wire_fields binding.scope).2.1 ordered
    f.points.blsCommitment (fun j => fields.val.points.fromRegisteredCredential_limbView
      base.layout.layout b.proof.columns.words binding.device.generators ordered j)

private theorem read_tom (points : Fin limbs → TomPoint) :
    readVector (fun word => readTomCompressed (bytes word)) 33 limbs (frameTomPointWords points) =
      some points := by
  let word := fun p : TomPoint => octets (encodeTomCompressed p)
  have length (p : TomPoint) : (word p).length = 33 := by
    cases p with
    | zero => rfl
    | some x y h =>
      simp [word, encodeTomCompressed, tomCanonicalCoordinates, bytes, octets, frameUint_length]
  exact @readVector_frame TomPoint (fun w => readTomCompressed (bytes w)) 33 limbs word points
    (fun i => length (points i)) (fun i => by
      simpa only [word, bytes_octets] using readTomCompressed_encode (points i))

theorem physical_of_frame {input : ByteArray} {envelope : Octets}
    {wire : CanonicalSelectedBbsReadback base envelope input}
    (a : CanonicalSelectedEphFrame wire) :
    readPhysicalSelectedEph wire = some ⟨a.proof.wire, a.tom, a.points, a.message⟩ := by
  have tomRead : readVector (fun w => readTomCompressed (bytes w)) 33 limbs
      a.proof.wire.tomCommitments = some a.tom := by
    rw [a.tomFrame, read_tom]
  simp only [readPhysicalSelectedEph, a.schemaWidth, ne_eq, not_true_eq_false, ite_false,
    readEPH_frame a.proof a.fits a.proofFrame, Option.bind_eq_bind, Option.bind_some, tomRead,
    readBindingTailPoints_frame a.points a.pointFrame, a.messageFrame]
  rfl

/-- The remaining EPH data of the original call. Wire and signing
message agreement use raw frame encodings. Arithmetic in the hints is
fixed by the public tables. Row agreement is pointwise on the operands
before any comparison result is used. -/
structure EphFacts (bls : Value → Option BlsG1) (c : BbsFacts binding s table)
    (shake : ByteArray → Prefix128) where
  component : Value
  fields : Packed base.transfer limbs
  wire : component.field ":wire" = some (.ofOctets (s.wire binding.scope).plugin.proof)
  params : component.field ":params" = some (.ofOctets (octets base.layout.params))
  inner : component.field ":inner-sha" = some (.ofOctets fields.val.innerSha)
  root : component.field ":root" = some (.ofOctets fields.val.root)
  proofBytes : bytes (s.wire binding.scope).plugin.proof =
    (fields.val.proof RegisteredCurveSuite.eph fields.property.1).frame.encode base.transfer
  messageBytes : frameDeviceMessage (annexDeviceMessageFields s.rebound.native.layout
    s.rebound.native.nonce (s.wire binding.scope).outer
    (fields.val.proof RegisteredCurveSuite.eph fields.property.1).frame.wire) = some fields.val.message
  nonce : fields.val.verifierNonce = s.rebound.native.nonce
  publicWords : OriginalEphPublicWords (r := s.rebound.native)
    (fields.val.prepared RegisteredCurveSuite.eph fields.property.1) profile table shake
  rows : EphRows bls component limbs base.transfer.reps
  operands :
    let f := bindCredentialPoints fields.val base.layout.layout c.b.proof.columns binding.device.generators
    rows.operands.Agrees ((f.prepared RegisteredCurveSuite.eph fields.property.1).comparisons
      (r := s.rebound.native) RegisteredCurveSuite.eph.bls RegisteredCurveSuite.eph.tom)
  outcomes : rows.operands.Holds RegisteredCurveSuite.eph.tom.identity

variable {c : BbsFacts binding s table}

omit [DecidableEq GT] in
theorem EphFacts.physical (e : EphFacts bls c shake) :
    let f := bindCredentialPoints e.fields.val base.layout.layout c.b.proof.columns binding.device.generators
    ∃ actual, readPhysicalSelectedEph (s.wire binding.scope) = some actual ∧
      f.checkPhysicalFields (r := s.rebound.native) RegisteredCurveSuite.eph e.fields.property.1
        binding.device actual = true := by
  intro f
  have frames := f.toOriginalFrames (r := s.rebound.native) RegisteredCurveSuite.eph e.fields.property.1
    (s.wire binding.scope) binding.device e.fields.property.2 e.proofBytes e.messageBytes e.nonce rfl
  have native := (frames.origin (c.limbs_eq e.fields)).native (s.wire_width binding.scope)
  exact ⟨_, physical_of_frame native.frame, decide_eq_true ⟨rfl, rfl, e.nonce, rfl⟩⟩

omit [DecidableEq GT] in
theorem EphFacts.public_check (e : EphFacts bls c shake) :
    let f := bindCredentialPoints e.fields.val base.layout.layout c.b.proof.columns binding.device.generators
    f.checkPublic (r := s.rebound.native) RegisteredCurveSuite.eph e.fields.property.1 profile table shake = true := by
  intro f
  have w := e.publicWords
  unfold EphFieldExport.checkPublic
  apply decide_eq_true
  exact ⟨w.innerSha, w.root, w.representative, w.sigR, w.hPoint, w.smScale,
    fun i => congrArg (fun x => x.transfer i) w.challenges,
    congrArg (·.curve) w.challenges, congrArg (·.link) w.challenges,
    fun i => congrArg (fun x => x.smBit i) w.challenges,
    fun i => congrArg (fun x => x.smPA i) w.challenges⟩

/-- Rebuild the tagged record from the fixed request, the selected
credential, and the two inner components. -/
def EphFacts.exported (e : EphFacts bls c shake) (joint : VerifierReadAlists) : Export :=
  ⟨e.fields.val.message, raw.1, family.nonceBytes n, base.scope.context, s.rows.envelope,
    base.layout.credentialIndex, base.layout.pluginIndex, joint, c.component, e.component, AuxiliaryLists.put e.fields.val⟩

private theorem packDecision (p : Prop) (inst : Decidable p) (h : p) :
    @decide p inst = true := @decide_eq_true p inst h

theorem EphFacts.inspected (e : EphFacts bls c shake) (joint : VerifierReadAlists)
    (key : pk.wire = base.scope.issuerKey) :
    (inspect bls binding pk n raw table shake e.fields.val.message s (e.exported joint).input).isSome = true := by
  let out := e.exported joint
  have decoded := out.decoded c.b c.read e.rows e.wire e.params e.inner e.root
  have packed : out.input.lists.read limbs base.transfer = some e.fields :=
    AuxiliaryLists.read_put e.fields.val e.fields.property.1 e.fields.property.2
  obtain ⟨actual, readPhys, frames⟩ := e.physical
  unfold inspect
  split
  · rename_i h
    cases h.symm.trans decoded
  rename_i ev h
  cases Option.some.inj (h.symm.trans decoded)
  split
  · rename_i h
    cases h.symm.trans packed
  rename_i fields h
  cases Option.some.inj (h.symm.trans packed)
  split
  · rename_i h
    cases h.symm.trans readPhys
  rename_i parsed h
  cases Option.some.inj (h.symm.trans readPhys)
  split
  case isFalse reject =>
    apply False.elim
    apply reject
    refine ⟨rfl, decide_eq_true ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      decide_eq_true ⟨rfl, rfl, rfl, rfl, rfl⟩, key, decide_eq_true ?_,
      decide_eq_true ⟨c.committed, c.signed, c.disclosures⟩, decide_eq_true ?_⟩
    · exact ⟨c.key.trans (s.wire binding.scope).issuer, c.issuer_eq,
        c.header.trans (s.wire binding.scope).header, c.presentationHeader⟩
    · exact ⟨congrArg SigGens.P1 c.generators, congrArg SigGens.Q1 c.generators,
        congrArg (fun g => List.ofFn g.H) c.generators, congrArg PedGens.Y0 c.pedersen,
        congrArg PedGens.Y1 c.pedersen⟩
  split
  case isFalse reject =>
    apply False.elim
    apply reject
    have pairing := c.pairing
    rw [c.issuer_eq] at pairing
    exact ⟨c.original_eq, selected_values_bound s binding.scope,
      decide_eq_true ⟨c.domainAddress, c.domainWord⟩, c.domain_eq,
      pairing, c.preimage_eq, c.challenge.trans c.b.challengeWord.symm⟩
  split
  · rfl
  · rename_i reject
    apply False.elim
    apply reject
    refine ⟨frames, e.public_check,
      (e.rows.operands.checkRecorded_iff (r := s.rebound.native) _).mpr e.outcomes, ?_⟩
    unfold EphSourceComparisons.checkRegisteredOperands
    exact packDecision _ _ e.operands.eq

private theorem build_credentials {context : Octets} {configs : List FullEnvelopeCredentialConfig}
    {plugins : List Octets} {input : ByteArray} {mapped : List (List Nat)}
    (rows : AcceptedFullSourceRows context configs plugins input mapped) :
    buildEnvelopeCredentials configs rows.presentation.credentials mapped = some rows.rows := by
  have count := congrArg List.length rows.disclosureCounts
  simp only [List.length_map] at count
  apply buildEnvelopeCredentials_of_origins count rows.mappedCount rows.rowCount
  intro i config credential values row hc hd hv hr
  obtain ⟨canonical, rfl, fit⟩ := rows.credentialRows i config credential values row hc hd hv hr
  exact canonical.origin fit

private theorem rows_unique {context : Octets} {configs : List FullEnvelopeCredentialConfig}
    {plugins : List Octets} {input : ByteArray} {mapped : List (List Nat)}
    (a b : AcceptedFullSourceRows context configs plugins input mapped) : a = b := by
  have presentation : a.presentation = b.presentation := Option.some.inj (a.build.1.symm.trans b.build.1)
  have built := build_credentials a
  rw [presentation] at built
  have rows := Option.some.inj (built.symm.trans (build_credentials b))
  cases a
  cases b
  cases presentation
  cases rows
  rfl

omit [DecidableEq GT] in
/-- The noncomputable selection in project cannot change any parsed
field or index. All selections arise from the same deterministic reads. -/
theorem selection_unique (a b : family.OriginalSourceSelection configs n raw) : a = b := by
  have rows := rows_unique a.rows b.rows
  have selected := a.selectedAt
  rw [rows] at selected
  have credential := Option.some.inj (selected.symm.trans b.selectedAt)
  have values := Option.some.inj (a.valuesAt.symm.trans b.valuesAt)
  cases a
  cases b
  cases rows
  cases credential
  cases values
  rfl

theorem EphFacts.projected (e : EphFacts bls c shake) (joint : VerifierReadAlists)
    (key : pk.wire = base.scope.issuerKey) :
    (project bls binding pk n raw table shake e.fields.val.message (e.exported joint).input).isSome = true := by
  unfold project
  split
  · rename_i h
    cases h.symm.trans s.rows.build.2
  · rename_i env built
    let selected := Classical.choice (selection_of_build family n binding.scope (raw := raw) built)
    change (inspect bls binding pk n raw table shake e.fields.val.message selected
      (e.exported joint).input).isSome = true
    rw [selection_unique selected s]
    exact e.inspected joint key

/-- Sufficient component-level conditions for the actual check. Neither
a successful projection nor a verifier verdict is an assumption. -/
theorem EphFacts.checked (e : EphFacts bls c shake) (key : pk.wire = base.scope.issuerKey)
    (P : OracleComp VerifierReads (Option ByteArray)) (joint : VerifierReadAlists)
    (preserved : joint.Extends (verifierReadAlists (verifierReadTrace table shake P))) :
    check bls binding pk n raw table shake P (e.exported joint).input = some e.fields.val.message := by
  have target : (e.exported joint).input.record.readOriginalTarget = some e.fields.val.message :=
    (e.exported joint).target_read
  unfold check
  rw [target, Option.bind_some, (e.exported joint).covers P table shake preserved, e.projected joint key]
  rfl

/-- Use precisely the real reader's retained cells. -/
theorem EphFacts.checked_trace (e : EphFacts bls c shake) (key : pk.wire = base.scope.issuerKey)
    (P : OracleComp VerifierReads (Option ByteArray)) :
    let trace := verifierReadAlists (verifierReadTrace table shake P)
    check bls binding pk n raw table shake P (e.exported trace).input = some e.fields.val.message :=
  e.checked key P _ ⟨fun _ _ h => h, fun _ _ h => h⟩

/-- Even allowing the application to choose the entire export, a
reader unconstrained by source semantics may accept empty bytes. At
those bytes every possible input to the checker fails. -/
theorem unchecked_reader
    (bls : Value → Option BlsG1)
    (binding : family.OriginalSourceBinding (profile := profile) configs
      (primitives base family.pairing family.bp2 issuer))
    (pk : family.issuerModel.PK) (n : Nonce)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (message : ByteArray) :
    let P : OracleComp VerifierReads (Option ByteArray) := pure (some message)
    let rows := publishedRowsAt
      (fun input => (fullEnvelopePlan configs base.scope.pluginIds input).getD []) table shake ByteArray.empty
    evalVerifierReads table shake P = some message ∧
      ∀ input, check bls binding pk n (ByteArray.empty, rows) table shake P input ≠ some message := by
  intro P rows
  refine ⟨rfl, ?_⟩
  intro input pass
  obtain ⟨src⟩ := (check_source pass).2.2
  have parsed := src.selection.rows.build.1
  unfold fullEnvelopePresentation readAnnexPresentation at parsed
  split at parsed <;> contradiction

/-- Component witnesses for an accepted call on a fixed presentation.
The target equality is the agreement of the original emitted signing
message with the independently framed EPH message. -/
structure Components (bls : Value → Option BlsG1)
    (binding : family.OriginalSourceBinding (profile := profile) configs
      (primitives base family.pairing family.bp2 issuer))
    (n : Nonce) (raw : DecoratedWire) (table : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (message : ByteArray) where
  selection : family.OriginalSourceSelection configs n raw
  bbs : BbsFacts binding selection table
  eph : EphFacts bls bbs shake
  target : eph.fields.val.message = message

private def invalidInput : Input :=
  ⟨.symbol ":invalid", ⟨[], (0,0), ⟨[], [], (0,0), [], [], [], []⟩, ⟨[], [], [], []⟩,
    ByteArray.empty, ByteArray.empty, [], [], 0, 0, (0,0), [], 0, 0, [], [], []⟩⟩

/-- A mathematical exporter for the single-enrollment theorem. It
keeps the original BBS and EPH component alists and constructs the outer
record and hints. Choice is only used to take component witnesses for
the actual accepted target, without executing ACL2 inside Lean. -/
noncomputable def assembled (bls : Value → Option BlsG1)
    (binding : family.OriginalSourceBinding (profile := profile) configs
      (primitives base family.pairing family.bp2 issuer))
    (n : Nonce) (raw : DecoratedWire) (table : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (P : OracleComp VerifierReads (Option ByteArray)) : Input := by
  classical
  exact match evalVerifierReads table shake P with
    | none => invalidInput
    | some m =>
      if h : Nonempty (Components bls binding n raw table shake m) then
        ((Classical.choice h).eph.exported (verifierReadAlists (verifierReadTrace table shake P))).input
      else invalidInput

theorem assembled_check (P : OracleComp VerifierReads (Option ByteArray))
    {message : ByteArray} (key : pk.wire = base.scope.issuerKey)
    (success : evalVerifierReads table shake P = some message)
    (source : Nonempty (Components bls binding n raw table shake message)) :
    check bls binding pk n raw table shake P (assembled bls binding n raw table shake P) = some message := by
  unfold assembled
  rw [success]
  dsimp only
  rw [dite_eq_left source]
  exact ((Classical.choice source).eph.checked_trace key P).trans
    (congrArg some (Classical.choice source).target)

/-- The exact checkedExports obligation of
provisioned_public_schema_checked_evidence_authentication. The original
public-schema deployment supplies the issuer wire. The decorated rows
are reconstructed from the public callbacks, so the exporter takes
only the original presentation bytes at its input. -/
theorem checkedExports_of_components
    (setup : SchemaRegistrationInput base template)
    (sourceFamily : ∀ d a, ConfiguredRawFamily (requestWithProvisionedDomain (setup.withDigest d).requestBase a)
      (setup.withDigest d).request Nonce K GT)
    (credentials : List FullEnvelopeCredentialConfig)
    (readFull : ∀ d a, (sourceFamily d a).issuerModel.PK → Nonce → ByteArray →
      OracleComp VerifierReads (Option ByteArray))
    (fixed : OriginalSourceInterpretation BlsG1 TomSource.Point BlsG2 GT GT L)
    (deployment : PublicSchemaSourceDeployment (profile := profile) setup sourceFamily credentials fixed)
    (issuer : BlsG2)
    (registered : ∀ d a, fixed = primitives (requestWithProvisionedDomain (setup.withDigest d).requestBase a)
      (sourceFamily d a).pairing (sourceFamily d a).bp2 issuer)
    (bls : Value → Option BlsG1)
    (source : ∀ d a (k : K) n table shake raw message,
      table setup.address = d →
      a = bbsScalarView (toFieldWord (fixedExpand table (bytes (configuredDomainPayload (setup.withDigest d).requestBase)) issuerDomainTag)) →
      raw.2 = publishedRowsAt
        (fun input => (fullEnvelopePlan credentials base.scope.pluginIds input).getD []) table shake raw.1 →
      evalVerifierReads table shake (readFull d a ((sourceFamily d a).issuerModel.pk k) n raw.1) = some message →
      Nonempty (Components bls (registeredBinding (deployment.binding d a) (registered d a))
        n raw table shake message)) :
    ∃ exported : BindingDigest → Nat → K → Nonce → (ByteArray → BindingDigest) →
        (ByteArray → Prefix128) → ByteArray → Input,
    ∀ d a (k : K) n table shake raw message,
      table setup.address = d →
      a = bbsScalarView (toFieldWord (fixedExpand table (bytes (configuredDomainPayload (setup.withDigest d).requestBase)) issuerDomainTag)) →
      raw.2 = publishedRowsAt
        (fun input => (fullEnvelopePlan credentials base.scope.pluginIds input).getD []) table shake raw.1 →
      evalVerifierReads table shake (readFull d a ((sourceFamily d a).issuerModel.pk k) n raw.1) = some message →
      check bls (registeredBinding (deployment.binding d a) (registered d a))
        ((sourceFamily d a).issuerModel.pk k) n raw table shake
        (readFull d a ((sourceFamily d a).issuerModel.pk k) n raw.1) (exported d a k n table shake raw.1) =
          some message := by
  refine ⟨fun d a k n table shake input =>
    assembled bls (registeredBinding (deployment.binding d a) (registered d a)) n
      (input, publishedRowsAt (fun x => (fullEnvelopePlan credentials base.scope.pluginIds x).getD [])
        table shake input) table shake (readFull d a ((sourceFamily d a).issuerModel.pk k) n input), ?_⟩
  rintro d a k n table shake ⟨input, rows⟩ message hit provisioned published accepted
  dsimp only at published
  subst rows
  exact assembled_check _ (deployment.registeredKey d a k) accepted
    (source d a k n table shake _ message hit provisioned rfl accepted)

end CommonEvidence
end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves
