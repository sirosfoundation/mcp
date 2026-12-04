-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SourceEphEquationCalls
import DeviceBinding.CanonicalApplication

namespace DeviceBinding.AcceptedTranscript

set_option maxHeartbeats 2300000

/-- The admitted source point operations and point encoders are fixed before
processing any presentation. The source group points retain their source
representation, and the two maps to the native groups are fixed here. -/
structure EphSourcePrimitiveInterpretation (Bls Tom : Type) where
  bls : BlsTransferInterpretation Bls
  tom : TomLinkInterpretation Tom
  encodeBls : Bls → ByteArray
  encodeTom : Tom → ByteArray
  blsWord : ∀ p, encodeBls p = encodeBlsG1Point (bls.point p).val
  tomWord : ∀ p, encodeTom p = encodeTomCompressed (tom.point p)

/-- Request and setup facts that remain fixed across original and replayed
presentations, including when a reader binds the actual disclosed scalars. -/
structure EphSourceRegistration {Bls Tom : Type} (primitive : EphSourcePrimitiveInterpretation Bls Tom)
    (profile : Profile) (limbs : Nat) (transfer : TransferConfig) (params : ByteArray)
    (pedersen : Socket.PedGens BlsG1) where
  width : Nat
  request : DeviceRegistrationMatches width limbs params profile transfer
  generators : Bls × Bls
  generator0 : primitive.bls.point generators.1 = pedersen.Y0
  generator1 : primitive.bls.point generators.2 = pedersen.Y1

namespace EphSourcePrimitiveInterpretation

variable {Bls Tom : Type} (primitive : EphSourcePrimitiveInterpretation Bls Tom)

/-- Frame the source-encoded Tom words in their original order. -/
def tomWords {n : Nat} (points : Fin n → Tom) : Octets :=
  (List.ofFn points).flatMap fun p => octets (primitive.encodeTom p)

/-- Frame one transfer first message in the original E1, Tom order. -/
def transferWord (point : Bls × Tom) : Octets :=
  octets (primitive.encodeBls point.1) ++ octets (primitive.encodeTom point.2)

private theorem tomWords_native {n : Nat} (points : Fin n → Tom) :
    primitive.tomWords points = frameTomPointWords (fun i => primitive.tom.point (points i)) := by
  unfold tomWords frameTomPointWords
  have mapRows : (List.ofFn points).map primitive.tom.point = List.ofFn (fun j => primitive.tom.point (points j)) :=
    List.map_ofFn
  rw [← mapRows, List.flatMap_map]
  simp only [primitive.tomWord]
  rfl

private theorem transferWord_native (point : Bls × Tom) :
    primitive.transferWord point = transferPointWord (primitive.bls.point point.1, primitive.tom.point point.2) := by
  rw [transferWord, primitive.blsWord, primitive.tomWord]
  rfl

private theorem blsPoint_of_word (source : Bls) (point : BlsG1)
    (h : primitive.encodeBls source = encodeBlsG1Point point.val) : primitive.bls.point source = point := by
  rw [primitive.blsWord] at h
  have left := readBlsG1_encode (allowIdentity := true) (primitive.bls.point source) (fun h => by cases h)
  have right := readBlsG1_encode (allowIdentity := true) point (fun h => by cases h)
  rw [h] at left
  exact Option.some.inj (left.symm.trans right)

end EphSourcePrimitiveInterpretation

variable {Bls Tom : Type} {limbs coreCount L : Nat} {profile : Profile}
variable {r : BbsEphRequest limbs coreCount L} {envelope : Octets} {input : ByteArray}
variable {wire : CanonicalSelectedBbsReadback r envelope input}

/-- Byte origins supplied by the single actual source parse. Every group
word here is the output of the fixed source codec at the actual source
point field. The independent proof and signing-message framings use those
same fields and the canonical selected readback. -/
structure SourceEphPrepared.SourceWireOrigin (source : SourceEphPrepared Bls Tom limbs r.transfer.reps)
    (wire : CanonicalSelectedBbsReadback r envelope input)
    (primitive : EphSourcePrimitiveInterpretation Bls Tom)
    (registered : EphSourceRegistration primitive profile limbs r.transfer r.layout.params r.pedersen) : Prop where
  fits : source.proof.frame.Fits r.transfer
  proof : bytes wire.plugin.proof = source.proof.frame.encode r.transfer
  message : frameDeviceMessage (annexDeviceMessageFields r.layout r.nonce wire.outer source.proof.frame.wire) =
    some source.message
  verifierNonce : source.verifierNonce = r.nonce
  nonce : source.proof.frame.wire.tail.noncePoint = frameSec1Finite source.noncePoint.x.val source.noncePoint.y.val
  commits : source.proof.frame.wire.tomCommitments = primitive.tomWords source.points.tomCommitment
  transfer : octets source.proof.frame.wire.tail.transfers =
    (List.ofFn source.points.transfer).flatMap primitive.transferWord
  curve : octets source.proof.frame.wire.tail.onCurve = primitive.tomWords source.points.curve
  link : octets source.proof.frame.wire.tail.link = primitive.tomWords source.points.link
  sm : octets source.proof.frame.wire.tail.scalarMultiplication =
    (List.ofFn source.points.sm).flatMap primitive.tomWords
  blsCommitment : ∀ j, primitive.encodeBls (source.points.blsCommitment j) =
    encodeBlsG1Point (wire.words.commitments (r.layout.layout.position j)).val
  generators : source.points.generators = registered.generators

variable {source : SourceEphPrepared Bls Tom limbs r.transfer.reps}
variable {primitive : EphSourcePrimitiveInterpretation Bls Tom}
variable {registered : EphSourceRegistration primitive profile limbs r.transfer r.layout.params r.pedersen}

/-- The fixed codec laws transport every source point word to the native
framing. No run supplies a new point interpretation. -/
theorem SourceEphPrepared.SourceWireOrigin.native (origin : source.SourceWireOrigin wire primitive registered)
    (schemaWidth : wire.selected.credential.core.schemaWidth = L) :
    source.WireOrigin wire primitive.bls primitive.tom := by
  refine ⟨origin.fits, origin.proof, origin.message, origin.verifierNonce, schemaWidth, origin.nonce,
    origin.commits.trans (primitive.tomWords_native _), ?_, origin.curve.trans (primitive.tomWords_native _),
    origin.link.trans (primitive.tomWords_native _), ?_,
    fun j => primitive.blsPoint_of_word _ _ (origin.blsCommitment j), ?_, ?_⟩
  · rw [origin.transfer]
    change (List.ofFn source.points.transfer).flatMap primitive.transferWord =
      (List.ofFn (fun j => (primitive.bls.point (source.points.transfer j).1,
        primitive.tom.point (source.points.transfer j).2))).flatMap transferPointWord
    have mapRows : (List.ofFn source.points.transfer).map (fun p => (primitive.bls.point p.1, primitive.tom.point p.2)) =
        List.ofFn (fun j => (primitive.bls.point (source.points.transfer j).1, primitive.tom.point (source.points.transfer j).2)) :=
      List.map_ofFn
    rw [← mapRows, List.flatMap_map]
    exact congrArg ((List.ofFn source.points.transfer).flatMap) (funext primitive.transferWord_native)
  · rw [origin.sm]
    change (List.ofFn source.points.sm).flatMap primitive.tomWords =
      (List.ofFn (fun i j => primitive.tom.point (source.points.sm i j))).flatMap frameTomPointWords
    have mapRows : (List.ofFn source.points.sm).map (fun p j => primitive.tom.point (p j)) =
        List.ofFn (fun i j => primitive.tom.point (source.points.sm i j)) := List.map_ofFn
    rw [← mapRows, List.flatMap_map]
    exact congrArg ((List.ofFn source.points.sm).flatMap) (funext primitive.tomWords_native)
  · rw [origin.generators]
    exact registered.generator0
  · rw [origin.generators]
    exact registered.generator1

private theorem powMod_zero_base (n p : Nat) (nonzero : n ≠ 0) : Nat.powMod 0 n p = 0 := by
  rw [Nat.powMod_def, zero_pow nonzero, Nat.zero_mod]

/-- A finite H result of the original source calculation forces both reduced
scalar operands to be nonzero. -/
theorem SourceEphPrepared.PublicOrigin.nonzero_residues
    {inner : BindingDigest} {answer : DeviceAnswer profile limbs r.transfer.reps r.transfer.bc}
    (observed : source.PublicOrigin inner answer) : source.representative ≠ 0 ∧ source.sigR ≠ 0 := by
  constructor
  · intro h
    have result := observed.hPoint
    rw [h, zero_mul, Nat.zero_mod, kestrelP256NaturalScale, ite_eq_left rfl] at result
    cases result
  · intro h
    have result := observed.hPoint
    have power := powMod_zero_base (p256Order - 2) p256Order (by decide)
    rw [h, power, mul_zero, Nat.zero_mod, kestrelP256NaturalScale, ite_eq_left rfl] at result
    cases result

/-- The verified local EPH input assembled from the original source parse and
checked comparison rows, under the fixed primitive interpretation. -/
structure AcceptedSourceEphInput (source : SourceEphPrepared Bls Tom limbs r.transfer.reps)
    (wire : CanonicalSelectedBbsReadback r envelope input) (primitive : EphSourcePrimitiveInterpretation Bls Tom)
    (inner : BindingDigest) (answer : DeviceAnswer profile limbs r.transfer.reps r.transfer.bc) : Prop where
  origin : source.WireOrigin wire primitive.bls primitive.tom
  observed : source.PublicOrigin inner answer
  checks : source.Checks (r := r) primitive.bls primitive.tom

/-- Build the accepted input from the source-encoded rows of the actual parse,
the common public observation and comparison results for exactly that tuple. -/
theorem AcceptedSourceEphInput.of_recorded_rows
    {inner : BindingDigest} {answer : DeviceAnswer profile limbs r.transfer.reps r.transfer.bc}
    (origin : source.SourceWireOrigin wire primitive registered)
    (schemaWidth : wire.selected.credential.core.schemaWidth = L)
    (observed : source.PublicOrigin inner answer)
    (outcomes : (source.comparisons (r := r) primitive.bls primitive.tom).Holds primitive.tom.identity) :
    AcceptedSourceEphInput source wire primitive inner answer := by
  obtain ⟨_, allowed, count, valid, _⟩ := registered.request
  obtain ⟨representative, nonceX⟩ := observed.nonzero_residues
  have guards := source.guards_of_publicOrigin inner answer observed allowed valid count representative nonceX
  exact ⟨origin.native schemaWidth, observed, source.checks_of_comparisons primitive.bls primitive.tom _ rfl outcomes guards⟩

/-- Equivalently consume the separately materialized source table. Its values
are already in the fixed source point types used by the primitive model. -/
theorem AcceptedSourceEphInput.of_matching_rows
    {inner : BindingDigest} {answer : DeviceAnswer profile limbs r.transfer.reps r.transfer.bc}
    (origin : source.SourceWireOrigin wire primitive registered)
    (schemaWidth : wire.selected.credential.core.schemaWidth = L)
    (observed : source.PublicOrigin inner answer)
    (actual : EphSourceComparisons Bls Tom limbs r.transfer.reps)
    (agrees : actual.Agrees (source.comparisons (r := r) primitive.bls primitive.tom))
    (outcomes : actual.Holds primitive.tom.identity) :
    AcceptedSourceEphInput source wire primitive inner answer := by
  rw [agrees.eq] at outcomes
  exact AcceptedSourceEphInput.of_recorded_rows origin schemaWidth observed outcomes

private theorem registeredRead_envelope {base : BbsEphRequest limbs coreCount L} {request : AnnexPresentationRequest}
    (registration : AnnexRequestRegistration base request) (out : BbsEphOutput registration.native)
    (read : readRegisteredBbsEphOutput base request envelope input = some ⟨registration, out⟩) :
    out.envelope = envelope := by
  unfold readRegisteredBbsEphOutput at read
  rw [registration.read] at read
  change (readBbsEphOutput registration.native envelope input >>= fun o =>
    some (⟨registration, o⟩ : (reg : AnnexRequestRegistration base request) × BbsEphOutput reg.native)) = _ at read
  obtain ⟨found, foundRead, same⟩ := Option.bind_eq_some_iff.mp read
  have eqOut := eq_of_heq (Sigma.mk.inj (Option.some.inj same)).2
  subst found
  unfold readBbsEphOutput at foundRead
  split at foundRead
  · cases foundRead
  · split at foundRead
    · cases foundRead
    · split at foundRead
      · cases foundRead
        rfl
      · cases foundRead

private theorem registeredRead_schemaWidth {base : BbsEphRequest limbs coreCount L} {request : AnnexPresentationRequest}
    (registration : AnnexRequestRegistration base request)
    (wire : CanonicalSelectedBbsReadback registration.native envelope input)
    (out : BbsEphOutput registration.native)
    (read : readRegisteredBbsEphOutput base request envelope input = some ⟨registration, out⟩) :
    wire.selected.credential.core.schemaWidth = L := by
  let r := registration.native
  have env := registeredRead_envelope registration out read
  obtain ⟨parsed, hp, hd⟩ := retainedStatement r.layout r.nonce (readBlsG1 true) readTomCompressed
    (readBindingTail readP256Compressed (readBlsG1 true) readTomCompressed) out.retained.retained.2.statement
  have retainedEnv := (retainConcreteAnnexEnvelope_original out.retained.retentionRead).2.1
  have parsedEnv : parsed.fields.env = out.envelope := by
    change octets (DeviceCanonicalCodecs.Stmt.decoded
      (codec r.layout r.nonce (readBlsG1 true) readTomCompressed
        (readBindingTail readP256Compressed (readBlsG1 true) readTomCompressed)) out.retained.retained.2.statement).env =
      out.envelope at retainedEnv
    simpa [hd, ParsedMessage.deviceMessage, bytes, octets] using retainedEnv
  obtain ⟨selected, selectedRead, core⟩ := readParsedMessage_selectedCredential hp
  rw [parsedEnv, env] at selectedRead
  have same := Option.some.inj (wire.selectionRead.symm.trans selectedRead)
  rw [same]
  exact (readCore_provenance core).1

/-- The selected credential width comes from the already-successful reader.
Only the source row, reply and comparison facts remain at the executed tuple. -/
theorem AcceptedSourceEphInput.of_registered_rows
    {base : BbsEphRequest limbs coreCount L} {request : AnnexPresentationRequest}
    (primitive : EphSourcePrimitiveInterpretation Bls Tom)
    (registered : EphSourceRegistration primitive profile limbs base.transfer base.layout.params base.pedersen)
    (registration : AnnexRequestRegistration base request)
    (wire : CanonicalSelectedBbsReadback registration.native envelope input)
    (source : SourceEphPrepared Bls Tom limbs registration.native.transfer.reps)
    (origin : source.SourceWireOrigin (r := registration.native) wire primitive registered)
    (inner : BindingDigest)
    (answer : DeviceAnswer profile limbs registration.native.transfer.reps registration.native.transfer.bc)
    (observed : source.PublicOrigin inner answer)
    (outcomes : (source.comparisons (r := registration.native) primitive.bls primitive.tom).Holds primitive.tom.identity)
    (out : BbsEphOutput registration.native)
    (read : readRegisteredBbsEphOutput base request envelope input = some ⟨registration, out⟩) :
    AcceptedSourceEphInput source wire primitive inner answer :=
  AcceptedSourceEphInput.of_recorded_rows origin (registeredRead_schemaWidth registration wire out read) observed outcomes

/-- Apply the accepted source input directly to an already successful original
registered read. The BBS setup and issuer domain facts are taken from that
read, and the original EPH signing message and binding address are retained. -/
theorem AcceptedSourceEphInput.nativeCheck_of_registeredRead
    {base : BbsEphRequest limbs coreCount L} {request : AnnexPresentationRequest}
    (registration : AnnexRequestRegistration base request)
    (wire : CanonicalSelectedBbsReadback registration.native envelope input)
    (source : SourceEphPrepared Bls Tom limbs registration.native.transfer.reps)
    (primitive : EphSourcePrimitiveInterpretation Bls Tom)
    (inner : BindingDigest)
    (answer : DeviceAnswer profile limbs registration.native.transfer.reps registration.native.transfer.bc)
    (accepted : AcceptedSourceEphInput source wire primitive inner answer)
    (out : BbsEphOutput registration.native)
    (read : readRegisteredBbsEphOutput base request envelope input = some ⟨registration, out⟩) :
    out.retained.retained.2.statement.val = source.message ∧
      out.retained.retained.2.wire.proof = bytes wire.plugin.proof ∧
      registration.native.codec.hashIn out.retained.retained.2.statement
        out.retained.retained.2.wire.first = (source.message, accepted.origin.frame.proof.wire.tail) ∧
      checkConcreteEPH (fun _ => InnerDigestSigning.p256Representative inner) base.pedersen answer
        out.retained.retained.2.statement out.retained.retained.2.wire = true := by
  have env := registeredRead_envelope registration out read
  have exactSelected : readSelectedCredential base.layout.credentialIndex envelope = some out.retained.selected := by
    rw [← env]
    exact out.retained.selectionRead
  have selected := Option.some.inj (wire.selectionRead.symm.trans exactSelected)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, domain⟩ := readBbsVerifierInput_original out.bbsRead
  have domainWire : base.hashToScalar bbsDomainDst
      (bbsDomainPayload wire.selected.credential.issuerPk wire.selected.credential.header base.generators) =
        some out.bbs.statement.domain := by
    rw [selected]
    exact domain
  have generators : ((base.generators.Q1 :: List.ofFn base.generators.H).all
        (fun point => point != 0 && point != base.generators.P1)) = true ∧
      (base.generators.Q1 :: List.ofFn base.generators.H).Nodup := by
    have readBbs := out.bbsRead
    unfold readBbsVerifierInput at readBbs
    dsimp only at readBbs
    split at readBbs
    · cases readBbs
    · rename_i h
      simpa only [AnnexRequestRegistration.native, not_or, Bool.not_eq_true', Bool.eq_true_eq_not_eq_false, not_not] using h
  obtain ⟨found, exactRead, message, proof, key, checks⟩ :=
    readRegisteredBbsEphOutput_acceptsEPH_of_preparedSource registration wire source primitive.bls primitive.tom
      accepted.origin inner answer accepted.observed accepted.checks out.bbs.statement.domain generators domainWire
  have eqOut := eq_of_heq (Sigma.mk.inj (Option.some.inj (exactRead.symm.trans read))).2
  subst found
  exact ⟨message, proof, key, checks⟩

end DeviceBinding.AcceptedTranscript
