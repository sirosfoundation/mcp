-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import OriginalEphExport
import DeviceBinding.PhysicalEphRead
import DeviceBinding.KestrelShortAffine
import DeviceBinding.RegisteredCurveSuite
import DeviceBinding.TomSourceReadback

namespace DeviceBinding.AcceptedTranscript

open SharedShaReplay SharedShaXmd

set_option maxHeartbeats 2300000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

/-- The nonzero canonical representative and nonce residue checked by
    source preparation force its actual H scale to be finite. -/
theorem kestrelP256LinkScale_finite {representative sigR : Nat}
    (mBound : representative < p256Order) (rBound : sigR < p256Order)
    (mNonzero : representative ≠ 0) (rNonzero : sigR ≠ 0) :
    ∃ point, kestrelP256NaturalScale (p256CanonicalCoordinates p256Generator)
      ((representative * Nat.powMod sigR (p256Order - 2) p256Order) % p256Order) = some point := by
  let m : P256Scalar := representative
  let r : P256Scalar := sigR
  have hm : m.val = representative := ZMod.val_natCast_of_lt mBound
  have hr : r.val = sigR := ZMod.val_natCast_of_lt rBound
  have hm0 : m ≠ 0 := fun h => mNonzero (hm.symm.trans (h ▸ ZMod.val_zero))
  have hr0 : r ≠ 0 := fun h => rNonzero (hr.symm.trans (h ▸ ZMod.val_zero))
  have inverse : Nat.powMod sigR (p256Order - 2) p256Order = r⁻¹.val := by
    rw [← hr, KestrelShortAffine.primeInverseWord_val (by decide : 2 < p256Order) r]
  let scale := representative * Nat.powMod sigR (p256Order - 2) p256Order
  have scaleField : (scale : P256Scalar) = m * r⁻¹ := by
    dsimp only [scale, m]
    rw [Nat.cast_mul, inverse, ZMod.natCast_zmod_val]
  have finite : p256RoundMultiple p256Generator scale ≠ 0 := by
    change (scale : P256Scalar) • p256Generator ≠ 0
    rw [scaleField]
    exact smul_ne_zero (mul_ne_zero hm0 (inv_ne_zero hr0)) p256Generator_ne_zero
  change ∃ p, kestrelP256NaturalScale (p256CanonicalCoordinates p256Generator) (scale % p256Order) = some p
  rw [kestrelP256Scale_eq_native]
  cases h : p256RoundMultiple p256Generator scale with
  | zero => exact (finite h).elim
  | some x y good => exact ⟨(x.val, y.val), rfl⟩

variable {Bls Tom : Type} {limbs coreCount L : Nat} {profile : Profile}
variable {r : BbsEphRequest limbs coreCount L} {envelope : Octets} {input : ByteArray}

/-- Use the genuine physical parser to obtain both enclosing frames from
    the matched decoded source rows. The issuer, registration and point
    codecs remain fixed and every input is a raw-field comparison. -/
theorem EphFieldExport.toOriginalFrames_ofPhysical
    (fields : EphFieldExport Bls Tom limbs r.transfer.reps)
    (primitive : EphSourcePrimitiveInterpretation Bls Tom) (bounded : fields.responses.Bounded r.transfer)
    (wire : CanonicalSelectedBbsReadback r envelope input)
    (registered : EphSourceRegistration primitive profile limbs r.transfer r.layout.params r.pedersen)
    (holder : fields.holderNonce.length = 32)
    {actual : PhysicalSelectedEphFields limbs r.transfer.reps}
    (read : readPhysicalSelectedEph wire = some actual)
    (decoded : (fields.proof primitive bounded).frame.wire = actual.wire)
    (message : fields.message = actual.message)
    (nonce : fields.verifierNonce = r.nonce)
    (generators : fields.points.generators = registered.generators) :
    OriginalEphSourceFrames (fields.prepared primitive bounded) wire primitive registered := by
  obtain ⟨frame, readWire, _, _, readMessage⟩ := readPhysicalSelectedEph_frames read
  have proof := EPHProofFrame.eq_of_wire frame.fits (fields.proof_fits primitive bounded holder)
    (readWire.trans decoded.symm)
  refine fields.toOriginalFrames primitive bounded wire registered holder ?_ ?_ nonce generators
  · rw [← proof]
    exact frame.proofFrame
  · rw [← proof, message, ← readMessage]
    exact frame.messageFrame

namespace RecordedEphRows

abbrev RawTom := Option (Nat × Nat)

structure PA where
  u1 : RawTom
  equations : List (EphEquality RawTom)

structure Transfer where
  z : Nat
  challenge : Nat
  lower : Nat
  upper : Nat
  challengeBound : Nat
  bls : EphEquality BlsG1
  tom : EphEquality RawTom

structure SM where
  alpha : Nat
  bit : Nat
  opening : Option (EphEquality (RawTom × RawTom))
  pa : PA

/-- Lists in the same row order as the four ACL2 comparison exports. BLS
    operands have already been interpreted through the fixed BLS model.
    Tom operands still carry their literal affine coordinates or identity. -/
structure Export where
  link : PA
  transfer : List Transfer
  curve : List (EphEquality RawTom)
  sm : List SM

def point (raw : RawTom) : Option TomSource.Point := by
  letI : Decidable (TomSource.admitted raw) := by
    rcases raw with _ | ⟨x, y⟩ <;> unfold TomSource.admitted <;> infer_instance
  exact if h : TomSource.admitted raw then some ⟨raw, TomSource.point_of_admitted raw h⟩ else none

theorem point_val {raw : RawTom} {out : TomSource.Point} (read : point raw = some out) :
    out.val = raw := by
  unfold point at read
  split at read
  · cases read
    rfl
  · cases read

private def vector {α : Type} (n : Nat) (xs : List α) : Option (Fin n → α) :=
  if h : xs.length = n then some (fun i => xs[i.val]'(h ▸ i.isLt)) else none

private def equalityRow {Raw Typed : Type} (read : Raw → Option Typed) (pair : EphEquality Raw) :
    Option (EphEquality Typed) := do
  let lhs ← read pair.1
  let rhs ← read pair.2
  pure (lhs, rhs)

private def readPA (raw : PA) : Option (EphPAComparisons TomSource.Point) := do
  let u1 ← point raw.u1
  let rows ← raw.equations.mapM (equalityRow point)
  let indexed ← vector 8 rows
  pure ⟨u1, indexed⟩

private def readTransfer (row : Transfer) : Option (EphTransferComparisons BlsG1 TomSource.Point) := do
  let tom ← equalityRow point row.tom
  pure ⟨row.z, row.challenge, row.lower, row.upper, row.challengeBound, row.bls, tom⟩

private def readCommitments (raw : RawTom × RawTom) : Option (TomSource.Point × TomSource.Point) := do
  let first ← point raw.1
  let second ← point raw.2
  pure (first, second)

private def readSM (row : SM) : Option (EphSMComparisons TomSource.Point) := do
  let opening ← row.opening.mapM (equalityRow readCommitments)
  let pa ← readPA row.pa
  pure ⟨row.alpha, row.bit, opening, pa⟩

/-- Interpret the source rows, checking lengths and coordinate admission
    before forming the indexed comparison table. -/
def Export.read (raw : Export) (limbs reps : Nat) :
    Option (EphSourceComparisons BlsG1 TomSource.Point limbs reps) := do
  let link ← readPA raw.link
  let transfer ← raw.transfer.mapM readTransfer >>= vector (limbs * reps)
  let curve ← raw.curve.mapM (equalityRow point) >>= vector 6
  let sm ← raw.sm.mapM readSM >>= vector 128
  pure ⟨link, transfer, curve, sm⟩

end RecordedEphRows

section RecordedComparisons

deriving instance DecidableEq for TransferPayload, PAResponse, SMResponse, DeviceResponses, WireEPH
deriving instance DecidableEq for EphPAComparisons, EphTransferComparisons, EphSMComparisons, EphSourceComparisons

/-- Check the literal exported fields against the already decoded physical
    proof, the emitted signing message and the fixed registry entries. -/
def EphFieldExport.checkPhysicalFields [DecidableEq Bls]
    (fields : EphFieldExport Bls Tom limbs r.transfer.reps)
    (primitive : EphSourcePrimitiveInterpretation Bls Tom) (bounded : fields.responses.Bounded r.transfer)
    (registered : EphSourceRegistration primitive profile limbs r.transfer r.layout.params r.pedersen)
    (actual : PhysicalSelectedEphFields limbs r.transfer.reps) : Bool :=
  decide ((fields.proof primitive bounded).frame.wire = actual.wire ∧ fields.message = actual.message ∧
    fields.verifierNonce = r.nonce ∧ fields.points.generators = registered.generators)

private def openingPasses [DecidableEq Tom] (row : EphSMComparisons Tom) : Bool :=
  match row.opening with
  | none => false
  | some (left, right) => decide (left = right)

private theorem openingPasses_iff [DecidableEq Tom] (row : EphSMComparisons Tom) :
    openingPasses row = true ↔ ∃ opened, row.opening = some opened ∧ opened.Holds := by
  cases h : row.opening with
  | none => simp [openingPasses, h]
  | some p =>
    obtain ⟨left, right⟩ := p
    simp [openingPasses, h, EphEquality.Holds]

/-- Test the actual source primitive comparisons and their actual range
    operands. There is no imported verifier verdict in these checks. -/
def EphSourceComparisons.checkRecorded [DecidableEq Bls] [DecidableEq Tom]
    (actual : EphSourceComparisons Bls Tom limbs r.transfer.reps) (identity : Tom) : Bool :=
  decide (actual.link.u1 ≠ identity ∧ (∀ i, (actual.link.rows i).1 = (actual.link.rows i).2) ∧
    (∀ i, let t := actual.transfer i
      t.lower ≤ t.z ∧ t.z < t.upper ∧ t.challenge < t.challengeBound ∧
      t.bls.1 = t.bls.2 ∧ t.tom.1 = t.tom.2) ∧
    (∀ i, (actual.curve i).1 = (actual.curve i).2) ∧
    (∀ i, let row := actual.sm i
      row.alpha ≠ 0 ∧ row.alpha < p256Order ∧ (row.bit = 0 ∨ row.bit = 1) ∧
      openingPasses row = true ∧ row.pa.u1 ≠ identity ∧ (∀ j, (row.pa.rows j).1 = (row.pa.rows j).2)))

theorem EphSourceComparisons.checkRecorded_iff [DecidableEq Bls] [DecidableEq Tom]
    (actual : EphSourceComparisons Bls Tom limbs r.transfer.reps) (identity : Tom) :
    actual.checkRecorded identity = true ↔ actual.Holds identity := by
  simp only [checkRecorded, decide_eq_true_eq, Holds, EphPAComparisons.Holds, EphTransferComparisons.Holds,
    EphSMComparisons.Holds, EphEquality.Holds, openingPasses_iff]
  tauto

/-- Check that the primitive operands returned by the source are the
    operands of the registered BLS and Tom computation at this tuple.
    This checks both sides of each equation before using any outcome. -/
noncomputable def EphSourceComparisons.checkRegisteredOperands
    (actual : EphSourceComparisons BlsG1 TomSource.Point limbs r.transfer.reps)
    (source : SourceEphPrepared BlsG1 TomSource.Point limbs r.transfer.reps) : Bool :=
  decide (actual = source.comparisons (r := r) RegisteredCurveSuite.eph.bls RegisteredCurveSuite.eph.tom)

/-- Construct the accepted EPH input from matched physical fields, the
    genuine public-word and operand checks and the selected BBS limb row.
    The returned native input carries the four individually checked source
    equation families. -/
theorem EphFieldExport.acceptedOriginalRows
    (fields : EphFieldExport BlsG1 TomSource.Point limbs r.transfer.reps)
    (bounded : fields.responses.Bounded r.transfer)
    (wire : CanonicalSelectedBbsReadback r envelope input)
    (registered : EphSourceRegistration RegisteredCurveSuite.eph profile limbs r.transfer r.layout.params r.pedersen)
    (holder : fields.holderNonce.length = 32)
    {actual : PhysicalSelectedEphFields limbs r.transfer.reps}
    (read : readPhysicalSelectedEph wire = some actual)
    (fieldsChecked : fields.checkPhysicalFields RegisteredCurveSuite.eph bounded registered actual = true)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (publicChecked : fields.checkPublic RegisteredCurveSuite.eph bounded profile table shake = true)
    (limb : ∀ j, fields.points.blsCommitment j = wire.words.commitments (r.layout.layout.position j))
    (rows : EphSourceComparisons BlsG1 TomSource.Point limbs r.transfer.reps)
    (rowsChecked : rows.checkRecorded RegisteredCurveSuite.eph.tom.identity = true)
    (sameOperands : rows.checkRegisteredOperands (r := r) (fields.prepared RegisteredCurveSuite.eph bounded) = true) :
    let source := fields.prepared RegisteredCurveSuite.eph bounded
    let valid : r.transfer.Valid := registered.request.2.2.2.1
    let answer := fixedDeviceAnswer table shake profile limbs r.transfer.reps r.transfer.bc
      (valid.challengeMax.trans (by decide)) (source.message, source.proof.frame.wire.tail)
    AcceptedSourceEphInput source wire RegisteredCurveSuite.eph (table source.message) answer := by
  obtain ⟨sameWire, message, nonce, generators⟩ := of_decide_eq_true fieldsChecked
  have original := fields.toOriginalFrames_ofPhysical RegisteredCurveSuite.eph bounded wire registered holder
    read sameWire message nonce generators
  have observed := fields.toOriginalPublicWords RegisteredCurveSuite.eph bounded profile table shake publicChecked
  have fixedLimbs : ∀ j, RegisteredCurveSuite.eph.bls.point (fields.points.blsCommitment j) =
      wire.words.commitments (r.layout.layout.position j) := limb
  have source := original.origin fixedLimbs
  have outcomes := (rows.checkRecorded_iff RegisteredCurveSuite.eph.tom.identity).mp rowsChecked
  have matched : rows = (fields.prepared RegisteredCurveSuite.eph bounded).comparisons (r := r)
      RegisteredCurveSuite.eph.bls RegisteredCurveSuite.eph.tom := of_decide_eq_true sameOperands
  rw [matched] at outcomes
  obtain ⟨frame, _, _, _, _⟩ := readPhysicalSelectedEph_frames read
  exact AcceptedSourceEphInput.of_recorded_rows source frame.schemaWidth
    (observed.origin registered.request.2.2.2.1) outcomes

end RecordedComparisons

end DeviceBinding.AcceptedTranscript

#print axioms DeviceBinding.AcceptedTranscript.kestrelP256LinkScale_finite
#print axioms DeviceBinding.AcceptedTranscript.EphFieldExport.toOriginalFrames_ofPhysical

#print axioms DeviceBinding.AcceptedTranscript.EphFieldExport.acceptedOriginalRows
