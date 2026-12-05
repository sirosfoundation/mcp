-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import OriginalSourceProjection

namespace DeviceBinding.AcceptedTranscript

open SharedShaReplay SharedShaXmd

set_option maxRecDepth 10000
set_option maxHeartbeats 2300000

variable {Bls Tom : Type} {limbs reps coreCount L : Nat}
variable {r : BbsEphRequest limbs coreCount L} {envelope : Octets} {input : ByteArray}

/-- The integer responses in the exported source proof. The indices are the
    literal transfer and SM row order of the source parser. -/
structure EphExportResponses (limbs reps : Nat) where
  transfer : Fin (limbs * reps) → Nat × Nat × Nat
  onCurve : Fin 8 → Nat
  link : Fin 12 → Nat
  roundScalar : SMRound → Nat
  roundBlind : SMRound → Fin 2 → Nat
  roundPA : SMRound → Fin 12 → Nat

/-- Scalar ranges of the actual accepted parse. The transfer integer is
    retained verbatim and has the width of the registered z field. -/
structure EphExportResponses.Bounded (cfg : TransferConfig) (responses : EphExportResponses limbs cfg.reps) : Prop where
  transferZ : ∀ i, (responses.transfer i).1 < 256 ^ ((cfg.bx + cfg.bc + cfg.bf + 7) / 8)
  transferBls : ∀ i, (responses.transfer i).2.1 < blsOrder
  transferTom : ∀ i, (responses.transfer i).2.2 < tomOrder
  onCurve : ∀ i, responses.onCurve i < tomOrder
  link : ∀ i, responses.link i < tomOrder
  roundScalar : ∀ i, responses.roundScalar i < p256Order
  roundBlind : ∀ i j, responses.roundBlind i j < tomOrder
  roundPA : ∀ i j, responses.roundPA i j < tomOrder

/-- The response columns in the source proof. These input lists preserve
    the ACL2 parse order and have no inferred fixed length. -/
structure EphResponseExportLists where
  transfer : List (Nat × Nat × Nat)
  onCurve : List Nat
  link : List Nat
  rounds : List (Nat × List Nat × List Nat)

namespace EphResponseExportLists

private def vector {α : Type} (n : Nat) (values : List α) : Option (Fin n → α) :=
  if h : values.length = n then some (fun i => values[i.val]'(h ▸ i.isLt)) else none

private theorem vector_keeps_order {α : Type} {n : Nat} {values : List α} {indexed : Fin n → α}
    (read : vector n values = some indexed) : List.ofFn indexed = values := by
  unfold vector at read
  split at read
  next size =>
    cases read
    cases size
    exact List.ofFn_getElem
  next => cases read

private def readRound (raw : Nat × List Nat × List Nat) : Option (Nat × (Fin 2 → Nat) × (Fin 12 → Nat)) := do
  let blind ← vector 2 raw.2.1
  let pa ← vector 12 raw.2.2
  pure (raw.1, blind, pa)

/-- Check every list length before giving an exported response a finite
    index. No response is padded or reduced when forming the typed rows. -/
def indexed (fields : EphResponseExportLists) (limbs reps : Nat) : Option (EphExportResponses limbs reps) := do
  let transfer ← vector (limbs * reps) fields.transfer
  let curve ← vector 8 fields.onCurve
  let link ← vector 12 fields.link
  let rounds ← fields.rounds.mapM readRound
  let round ← vector 128 rounds
  pure ⟨transfer, curve, link, fun i => (round i).1, fun i => (round i).2.1, fun i => (round i).2.2⟩

private theorem readRound_keeps_order {raw : Nat × List Nat × List Nat}
    {alpha : Nat} {blind : Fin 2 → Nat} {pa : Fin 12 → Nat}
    (read : readRound raw = some (alpha, blind, pa)) :
    (alpha, List.ofFn blind, List.ofFn pa) = raw := by
  obtain ⟨b, hb, more⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨p, hp, result⟩ := Option.bind_eq_some_iff.mp more
  change some (raw.1, b, p) = some (alpha, blind, pa) at result
  cases result
  rw [vector_keeps_order hb, vector_keeps_order hp]

private def unpackRound (x : Nat × (Fin 2 → Nat) × (Fin 12 → Nat)) : Nat × List Nat × List Nat :=
  (x.1, List.ofFn x.2.1, List.ofFn x.2.2)

private theorem roundList_keeps_order {raw : List (Nat × List Nat × List Nat)}
    {typed : List (Nat × (Fin 2 → Nat) × (Fin 12 → Nat))}
    (read : raw.mapM readRound = some typed) : typed.map unpackRound = raw := by
  induction raw generalizing typed with
  | nil =>
    cases read
    rfl
  | cons first tail ih =>
    rw [List.mapM_cons] at read
    obtain ⟨word, hWord, rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨extra, hExtra, result⟩ := Option.bind_eq_some_iff.mp rest
    cases result
    exact congrArg₂ List.cons (readRound_keeps_order hWord) (ih hExtra)

/-- Every indexed integer row is the corresponding original list entry. -/
theorem indexed_keeps_order {fields : EphResponseExportLists}
    {rows : EphExportResponses limbs reps} (read : fields.indexed limbs reps = some rows) :
    List.ofFn rows.transfer = fields.transfer ∧ List.ofFn rows.onCurve = fields.onCurve ∧
      List.ofFn rows.link = fields.link ∧
      List.ofFn (fun i => (rows.roundScalar i, List.ofFn (rows.roundBlind i), List.ofFn (rows.roundPA i))) =
        fields.rounds := by
  obtain ⟨transfer, hTransfer, next⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨curve, hCurve, next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨link, hLink, next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨rounds, hRounds, next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨round, hRound, result⟩ := Option.bind_eq_some_iff.mp next
  change some (⟨transfer, curve, link, fun i => (round i).1, fun i => (round i).2.1, fun i => (round i).2.2⟩ :
    EphExportResponses limbs reps) = some rows at result
  cases result
  refine ⟨vector_keeps_order hTransfer, vector_keeps_order hCurve, vector_keeps_order hLink, ?_⟩
  change List.ofFn (unpackRound ∘ round) = fields.rounds
  rw [← List.map_ofFn, vector_keeps_order hRound]
  exact roundList_keeps_order hRounds

/-- Check the source ranges before constructing any bounded protocol scalar. -/
def boundedIndexed (fields : EphResponseExportLists) (limbs : Nat) (cfg : TransferConfig) :
    Option { rows : EphExportResponses limbs cfg.reps // rows.Bounded cfg } := do
  let rows ← fields.indexed limbs cfg.reps
  if h : (∀ i, (rows.transfer i).1 < 256 ^ ((cfg.bx + cfg.bc + cfg.bf + 7) / 8)) ∧
         (∀ i, (rows.transfer i).2.1 < blsOrder) ∧ (∀ i, (rows.transfer i).2.2 < tomOrder) ∧
         (∀ i, rows.onCurve i < tomOrder) ∧ (∀ i, rows.link i < tomOrder) ∧
         (∀ i, rows.roundScalar i < p256Order) ∧ (∀ i j, rows.roundBlind i j < tomOrder) ∧
         (∀ i j, rows.roundPA i j < tomOrder)
  then
    let ⟨z, bls, tom, curve, link, alpha, blind, pa⟩ := h
    some ⟨rows, ⟨z, bls, tom, curve, link, alpha, blind, pa⟩⟩
  else none

theorem boundedIndexed_indexed {fields : EphResponseExportLists} {cfg : TransferConfig}
    {rows : { rows : EphExportResponses limbs cfg.reps // rows.Bounded cfg }}
    (read : fields.boundedIndexed limbs cfg = some rows) :
    fields.indexed limbs cfg.reps = some rows.val := by
  obtain ⟨indexed, hIndexed, checked⟩ := Option.bind_eq_some_iff.mp read
  split at checked
  · cases checked
    exact hIndexed
  · cases checked

end EphResponseExportLists

/-- The selected EPH export after reading the indexed source rows and
    interpreting source points under the fixed primitive representation. -/
structure EphFieldExport (Bls Tom : Type) (limbs reps : Nat) where
  holderNonce : Octets
  nonce : SourceEphNoncePoint
  points : RetainedEphPointRows Bls Tom limbs reps
  responses : EphExportResponses limbs reps
  message : ByteArray
  verifierNonce : ByteArray
  innerSha : Octets
  root : Octets
  representative : Nat
  sigR : Nat
  hPoint : Nat × Nat
  challenges : SourceEphChallengeRows limbs reps
  smScale : SMRound → P256SourceCoordinates

/-- Point columns of the original source record. Point representations
    are supplied by the fixed source interpretation. -/
structure EphPointExportLists (Bls Tom : Type) where
  blsCommitment : List Bls
  tomCommitment : List Tom
  generators : Bls × Bls
  transfer : List (Bls × Tom)
  curve : List Tom
  link : List Tom
  sm : List (List Tom)

/-- Collect the source point columns at their original sizes and indices. -/
def EphPointExportLists.indexed (raw : EphPointExportLists Bls Tom) (limbs reps : Nat) :
    Option (RetainedEphPointRows Bls Tom limbs reps) := do
  let limb ← EphResponseExportLists.vector limbs raw.blsCommitment
  let tom ← EphResponseExportLists.vector limbs raw.tomCommitment
  let transfer ← EphResponseExportLists.vector (limbs * reps) raw.transfer
  let curve ← EphResponseExportLists.vector 9 raw.curve
  let link ← EphResponseExportLists.vector 12 raw.link
  let smRows ← raw.sm.mapM (EphResponseExportLists.vector 14)
  let sm ← EphResponseExportLists.vector 128 smRows
  pure ⟨limb, tom, raw.generators, transfer, curve, link, sm⟩

/-- The selected source record after interpreting octets and point values.
    Counts, the P-256 nonce equation and scalar ranges are checked in Lean. -/
structure EphFieldExportLists (Bls Tom : Type) where
  holderNonce : Octets
  nonce : Nat × Nat
  points : EphPointExportLists Bls Tom
  responses : EphResponseExportLists
  message : ByteArray
  verifierNonce : ByteArray
  innerSha : Octets
  root : Octets
  representative : Nat
  sigR : Nat
  hPoint : Nat × Nat
  transferChallenges : List Nat
  curveChallenge : Nat
  linkChallenge : Nat
  smBits : List Nat
  smPA : List Nat
  smScale : List P256SourceCoordinates

namespace EphFieldExportLists

private def checkedNonce (pair : Nat × Nat) : Option SourceEphNoncePoint :=
  if h : pair.1 < tomOrder ∧ pair.2 < tomOrder ∧
    ((pair.2 : Int)^2) % (tomOrder : Int) =
      ((pair.1 : Int)^3 - 3*pair.1 + (p256BInteger : Int)) % (tomOrder : Int) then
    some ⟨⟨pair.1, h.1⟩, ⟨pair.2, h.2.1⟩, h.2.2⟩
  else none

/-- Decode the retained ACL2 rows into indexed Lean fields, preserving
    the actual target and public words. No equation verdict is supplied. -/
def read (raw : EphFieldExportLists Bls Tom) (limbs : Nat) (cfg : TransferConfig) :
    Option { fields : EphFieldExport Bls Tom limbs cfg.reps //
      fields.responses.Bounded cfg ∧ fields.holderNonce.length = 32 } := do
  let nonce ← checkedNonce raw.nonce
  let points ← raw.points.indexed limbs cfg.reps
  let responses ← raw.responses.boundedIndexed limbs cfg
  let transfer ← EphResponseExportLists.vector (limbs * cfg.reps) raw.transferChallenges
  let bits ← EphResponseExportLists.vector 128 raw.smBits
  let pa ← EphResponseExportLists.vector 128 raw.smPA
  let scale ← EphResponseExportLists.vector 128 raw.smScale
  if holder : raw.holderNonce.length = 32 then
    some ⟨⟨raw.holderNonce, nonce, points, responses.val, raw.message, raw.verifierNonce,
      raw.innerSha, raw.root, raw.representative, raw.sigR, raw.hPoint,
      ⟨transfer, raw.curveChallenge, raw.linkChallenge, bits, pa⟩, scale⟩, responses.property, holder⟩
  else none

end EphFieldExportLists

namespace EphFieldExport

variable {cfg : TransferConfig} (fields : EphFieldExport Bls Tom limbs cfg.reps)
variable (primitive : EphSourcePrimitiveInterpretation Bls Tom)
variable (bounded : fields.responses.Bounded cfg)

/-- Reassemble the EPH proof using the exact integers from the export and
    the fixed encodings of the exported point columns. -/
def proof : SourceEphProofRows limbs cfg.reps where
  holderNonce := fields.holderNonce
  noncePoint := octets (frameSec1Finite fields.nonce.x.val fields.nonce.y.val)
  tomCommitments := primitive.tomWords fields.points.tomCommitment
  transferFirst i := primitive.transferWord (fields.points.transfer i)
  onCurveFirst := primitive.tomWords fields.points.curve
  linkFirst := primitive.tomWords fields.points.link
  roundFirst i := primitive.tomWords (fields.points.sm i)
  transfer i := ⟨(fields.responses.transfer i).1,
    ⟨(fields.responses.transfer i).2.1, bounded.transferBls i⟩,
    ⟨(fields.responses.transfer i).2.2, bounded.transferTom i⟩⟩
  onCurve i := ⟨fields.responses.onCurve i, bounded.onCurve i⟩
  link i := ⟨fields.responses.link i, bounded.link i⟩
  sm i := ⟨⟨fields.responses.roundScalar i, bounded.roundScalar i⟩,
    fun j => ⟨fields.responses.roundBlind i j, bounded.roundBlind i j⟩,
    fun j => ⟨fields.responses.roundPA i j, bounded.roundPA i j⟩⟩

theorem proof_values :
    let proof := fields.proof primitive bounded
    (∀ i, ((proof.transfer i).z, (proof.transfer i).s1.val, (proof.transfer i).s2.val) =
      fields.responses.transfer i) ∧
    (∀ i, (proof.onCurve i).val = fields.responses.onCurve i) ∧
    (∀ i, (proof.link i).val = fields.responses.link i) ∧
    (∀ i, (proof.sm i).alpha.val = fields.responses.roundScalar i) ∧
    (∀ i j, ((proof.sm i).blinds j).val = fields.responses.roundBlind i j) ∧
    ∀ i j, ((proof.sm i).pa j).val = fields.responses.roundPA i j :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem tomWordLength (point : Tom) : (octets (primitive.encodeTom point)).length = 33 := by
  rw [primitive.tomWord]
  cases primitive.tom.point point with
  | zero => rfl
  | some x y h => simp [encodeTomCompressed, tomCanonicalCoordinates, bytes, octets, frameUint_length]

private theorem tomWordsLength {n : Nat} (points : Fin n → Tom) :
    (primitive.tomWords points).length = n * 33 := by
  unfold EphSourcePrimitiveInterpretation.tomWords
  rw [flatMap_fixedLength _ (tomWordLength primitive) _, List.length_ofFn]

private theorem transferWordLength (point : Bls × Tom) : (primitive.transferWord point).length = 81 := by
  unfold EphSourcePrimitiveInterpretation.transferWord
  rw [List.length_append, primitive.blsWord, encodeBlsG1Point_length, tomWordLength primitive]

/-- Every first-message span follows from the fixed point encoders.
    Only the original holder nonce length remains a wire length input. -/
theorem proof_fits (holder : fields.holderNonce.length = 32) :
    ((fields.proof primitive bounded).frame).Fits cfg := by
  constructor
  · exact holder
  · simp [SourceEphProofRows.frame, proof, frameSec1Finite, octets, bytes, frameUint_length]
  · change (primitive.tomWords fields.points.tomCommitment).length = 33 * limbs
    rw [tomWordsLength primitive, Nat.mul_comm]
  · exact fun i => transferWordLength primitive (fields.points.transfer i)
  · exact fun j i => bounded.transferZ (finProdFinEquiv (j,i))
  · exact tomWordsLength primitive fields.points.curve
  · exact tomWordsLength primitive fields.points.link
  · exact fun i => tomWordsLength primitive (fields.points.sm i)
  · exact bounded.roundScalar

/-- The typed source tuple preserves the input signing message, actual
    observed public fields and point values. -/
def prepared : SourceEphPrepared Bls Tom limbs cfg.reps where
  proof := fields.proof primitive bounded
  points := fields.points
  noncePoint := fields.nonce
  message := fields.message
  verifierNonce := fields.verifierNonce
  innerSha := fields.innerSha
  root := fields.root
  representative := fields.representative
  sigR := fields.sigR
  hPoint := fields.hPoint
  challenges := fields.challenges
  smScale := fields.smScale

private theorem flattenMap {α : Type} (f : α → Octets) (xs : List α) :
    (xs.map f).flatten = xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, ih]

private theorem transferWire :
    octets (fields.proof primitive bounded).frame.wire.tail.transfers =
      (List.ofFn fields.points.transfer).flatMap primitive.transferWord := by
  change octets (firstBytes (fun i : Fin (limbs * cfg.reps) =>
    (primitive.transferWord (fields.points.transfer i), _))) = _
  simp only [firstBytes, octets, bytes, List.toList_toArray]
  change (List.ofFn (primitive.transferWord ∘ fields.points.transfer)).flatten = _
  rw [← List.map_ofFn, flattenMap]

private theorem smWire :
    octets (fields.proof primitive bounded).frame.wire.tail.scalarMultiplication =
      (List.ofFn fields.points.sm).flatMap primitive.tomWords := by
  change octets (firstBytes (fun i : SMRound => (primitive.tomWords (fields.points.sm i), _))) = _
  simp only [firstBytes, octets, bytes, List.toList_toArray]
  change (List.ofFn (primitive.tomWords ∘ fields.points.sm)).flatten = _
  rw [← List.map_ofFn, flattenMap]

variable {profile : Profile}

/-- Recover the exact source point frames from the raw rows. The literal
    serialized proof and message are the only enclosing codec equalities. -/
theorem toOriginalFrames (fields : EphFieldExport Bls Tom limbs r.transfer.reps)
    (primitive : EphSourcePrimitiveInterpretation Bls Tom) (bounded : fields.responses.Bounded r.transfer)
    (wire : CanonicalSelectedBbsReadback r envelope input)
    (registered : EphSourceRegistration primitive profile limbs r.transfer r.layout.params r.pedersen)
    (holder : fields.holderNonce.length = 32)
    (proofBytes : bytes wire.plugin.proof = (fields.proof primitive bounded).frame.encode r.transfer)
    (messageBytes : frameDeviceMessage (annexDeviceMessageFields r.layout r.nonce wire.outer
      (fields.proof primitive bounded).frame.wire) = some fields.message)
    (nonceBytes : fields.verifierNonce = r.nonce)
    (generators : fields.points.generators = registered.generators) :
    OriginalEphSourceFrames (fields.prepared primitive bounded) wire primitive registered := by
  refine ⟨fields.proof_fits primitive bounded holder, proofBytes, messageBytes, nonceBytes, ?_, rfl,
    fields.transferWire primitive bounded, ?_, ?_, fields.smWire primitive bounded, generators⟩
  · simp only [prepared, SourceEphProofRows.frame, proof, EPHProofFrame.wire, bytes_octets]
  · simp [prepared, SourceEphProofRows.frame, proof, EPHProofFrame.wire, octets, bytes]
  · simp [prepared, SourceEphProofRows.frame, proof, EPHProofFrame.wire, octets, bytes]

/-- Compare the original exported public words with the same typed SHA and
    SHAKE tables. Each row is checked in its original source order. -/
def checkPublic (fields : EphFieldExport Bls Tom limbs r.transfer.reps)
    (primitive : EphSourcePrimitiveInterpretation Bls Tom) (bounded : fields.responses.Bounded r.transfer)
    (profile : Profile) (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) : Bool :=
  let tail := (fields.proof primitive bounded).frame.wire.tail
  let inner := table fields.message
  let root := table (bindingAddress inner tail)
  let expected := SourceEphChallengeRows.ofPublicTables (fun key => table (bytes key))
    (fun key => shake (bytes key)) profile limbs r.transfer.reps r.transfer.bc root
  decide (fields.innerSha = frameUint 32 inner.val ∧
    fields.root = frameUint 32 root.val ∧
    fields.representative = unsigned fields.innerSha % p256Order ∧
    fields.sigR = fields.nonce.x.val % p256Order ∧
    kestrelP256NaturalScale (p256CanonicalCoordinates p256Generator)
      ((fields.representative * Nat.powMod fields.sigR (p256Order - 2) p256Order) % p256Order) =
        some fields.hPoint ∧
    (∀ i, fields.smScale i = kestrelP256NaturalScale (some (fields.nonce.x.val, fields.nonce.y.val))
      (fields.responses.roundScalar i % p256Order)) ∧
    (∀ i, fields.challenges.transfer i = expected.transfer i) ∧
    fields.challenges.curve = expected.curve ∧
    fields.challenges.link = expected.link ∧
    (∀ i, fields.challenges.smBit i = expected.smBit i) ∧
    ∀ i, fields.challenges.smPA i = expected.smPA i)

/-- The byte-table and arithmetic checks construct the public-word
    witness used by the original selected-reader comparison. -/
theorem toOriginalPublicWords (fields : EphFieldExport Bls Tom limbs r.transfer.reps)
    (primitive : EphSourcePrimitiveInterpretation Bls Tom) (bounded : fields.responses.Bounded r.transfer)
    (profile : Profile) (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (checked : fields.checkPublic primitive bounded profile table shake = true) :
    OriginalEphPublicWords (r := r) (fields.prepared primitive bounded) profile table shake := by
  unfold checkPublic at checked
  obtain ⟨inner, root, representative, residue, hPoint, smScale, tr, curve, link, bit, pa⟩ :=
    of_decide_eq_true checked
  refine ⟨inner, root, representative, residue, hPoint, smScale, ?_⟩
  let key := (fields.message, (fields.proof primitive bounded).frame.wire.tail)
  let expected := SourceEphChallengeRows.ofPublicTables (fun addr => table (bytes addr))
    (fun addr => shake (bytes addr)) profile limbs r.transfer.reps r.transfer.bc (fixedRoot table key)
  change fields.challenges = expected
  have smBit : fields.challenges.smBit = expected.smBit := funext bit
  have smPA : fields.challenges.smPA = expected.smPA := funext pa
  have transfer : fields.challenges.transfer = expected.transfer := funext tr
  change fields.challenges.curve = expected.curve at curve
  change fields.challenges.link = expected.link at link
  cases h₁ : fields.challenges
  cases h₂ : expected
  rw [h₁, h₂] at transfer curve link smBit smPA
  simp only [SourceEphChallengeRows.mk.injEq]
  exact ⟨transfer, curve, link, smBit, smPA⟩

end EphFieldExport
end DeviceBinding.AcceptedTranscript

#print axioms DeviceBinding.AcceptedTranscript.EphResponseExportLists.indexed_keeps_order
#print axioms DeviceBinding.AcceptedTranscript.EphFieldExportLists.read
#print axioms DeviceBinding.AcceptedTranscript.EphFieldExport.toOriginalFrames
#print axioms DeviceBinding.AcceptedTranscript.EphFieldExport.toOriginalPublicWords
