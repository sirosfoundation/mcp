-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import OriginalRegisteredCurves

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves

open AcceptedTranscript SharedShaXmd

/-- The original decoded CD5 columns after interpreting the source E1 carrier.
The fields retain the source order; the challenge is the last scalar word. -/
structure BbsSourceColumns (undisclosed committed : Nat) where
  abar : BlsG1
  bbar : BlsG1
  d : BlsG1
  ehat : Nat
  r1hat : Nat
  r3hat : Nat
  hidden : List Nat
  commitments : List BlsG1
  openings : List Nat
  challenge : Nat
  hiddenLength : hidden.length = undisclosed
  commitmentsLength : commitments.length = committed
  openingsLength : openings.length = committed

namespace BbsSourceColumns

variable {undisclosed committed : Nat}

def first (columns : BbsSourceColumns undisclosed committed) : List BlsG1 :=
  [columns.abar, columns.bbar, columns.d]

def responses (columns : BbsSourceColumns undisclosed committed) : List Nat :=
  [columns.ehat, columns.r1hat, columns.r3hat] ++ columns.hidden

def openingsAndChallenge (columns : BbsSourceColumns undisclosed committed) : List Nat :=
  columns.openings ++ [columns.challenge]

private def exactColumn {A : Type} {n : Nat} (xs : List A) (length : xs.length = n)
    (i : Fin n) : A :=
  xs[i.val]'(length ▸ i.isLt)

private theorem ofFn_exactColumn {A : Type} {n : Nat} (xs : List A) (length : xs.length = n) :
    List.ofFn (exactColumn xs length) = xs := by
  subst n
  exact List.ofFn_getElem

private theorem responsesLength (columns : BbsSourceColumns undisclosed committed) :
    columns.responses.length = 3 + undisclosed := by
  simp [responses, columns.hiddenLength]
  omega

private theorem openingsAndChallengeLength (columns : BbsSourceColumns undisclosed committed) :
    columns.openingsAndChallenge.length = committed + 1 := by
  simp [openingsAndChallenge, columns.openingsLength]

def words (columns : BbsSourceColumns undisclosed committed) :
    CD5SourceWords BlsG1 undisclosed committed where
  firstPoints := exactColumn columns.first rfl
  responses := exactColumn columns.responses columns.responsesLength
  commitments := exactColumn columns.commitments columns.commitmentsLength
  openingsAndChallenge := exactColumn columns.openingsAndChallenge columns.openingsAndChallengeLength

@[simp] theorem words_first (columns : BbsSourceColumns undisclosed committed) :
    List.ofFn columns.words.firstPoints = columns.first :=
  ofFn_exactColumn (n := 3) columns.first rfl

@[simp] theorem words_responses (columns : BbsSourceColumns undisclosed committed) :
    List.ofFn columns.words.responses = columns.responses :=
  ofFn_exactColumn _ columns.responsesLength

@[simp] theorem words_commitments (columns : BbsSourceColumns undisclosed committed) :
    List.ofFn columns.words.commitments = columns.commitments :=
  ofFn_exactColumn _ columns.commitmentsLength

@[simp] theorem words_openingsAndChallenge (columns : BbsSourceColumns undisclosed committed) :
    List.ofFn columns.words.openingsAndChallenge = columns.openingsAndChallenge :=
  ofFn_exactColumn _ columns.openingsAndChallengeLength

@[simp] theorem words_challenge (columns : BbsSourceColumns undisclosed committed) :
    columns.words.openingsAndChallenge (Fin.last committed) = columns.challenge := by
  have atTail : columns.openings.length ≤ committed := columns.openingsLength.le
  simp [words, exactColumn, openingsAndChallenge, List.getElem_append_right atTail,
    columns.openingsLength]

/-- The original CD5 `proof_to_octets` order on the supplied columns. -/
def frame (columns : BbsSourceColumns undisclosed committed) : Octets :=
  frameUint 8 committed ++ columns.first.flatMap serializeG1 ++
    columns.responses.flatMap (frameUint 32) ++ columns.commitments.flatMap serializeG1 ++
    columns.openingsAndChallenge.flatMap (frameUint 32)

theorem words_frame (columns : BbsSourceColumns undisclosed committed) :
    columns.words.frame serializeG1 = columns.frame := by
  change frameUint 8 committed ++ (List.ofFn columns.words.firstPoints).flatMap serializeG1 ++
    (List.ofFn columns.words.responses).flatMap (frameUint 32) ++
    (List.ofFn columns.words.commitments).flatMap serializeG1 ++
    (List.ofFn columns.words.openingsAndChallenge).flatMap (frameUint 32) = columns.frame
  simp only [frame, words_first, words_responses, words_commitments, words_openingsAndChallenge]

private theorem readSourcePoint {point : BlsG1} (nonidentity : point ≠ 0) :
    readBlsG1 false (bytes (serializeG1 point)) = some point := by
  rw [serializeG1, bytes_octets]
  exact readBlsG1_encode point (fun _ h => nonidentity (Subtype.ext h))

/-- The nonidentity and scalar guards on an original row suffice for the
native CD5 read. This also applies to rows without the selected device plugin. -/
theorem readProofWords {L : Nat} {credential : PresentationCredential}
    (columns : BbsSourceColumns (L - credential.disclosed.length) committed)
    (original : columns.frame = credential.bbsProof)
    (first : ∀ p ∈ columns.first, p ≠ 0)
    (commitments : ∀ p ∈ columns.commitments, p ≠ 0)
    (responses : ∀ x ∈ columns.responses, 0 < x ∧ x < blsOrder)
    (openings : ∀ x ∈ columns.openingsAndChallenge, 0 < x ∧ x < blsOrder)
    (disclosedFit : credential.disclosed.length ≤ L)
    (committedFit : committed ≤ L - credential.disclosed.length) (width : L ≤ 128) :
    let words := columns.words.native serializeG1 id
    words.Canonical ∧ words.frame = credential.bbsProof ∧
      readBbsProofWords L credential.disclosed.length committed credential.bbsProof = some words := by
  refine columns.words.readBbsProofWords serializeG1 id (columns.words_frame.trans original)
    (fun i => readSourcePoint (first _ ?_)) (fun i => readSourcePoint (commitments _ ?_))
    (fun i => responses _ ?_) (fun i => openings _ ?_) disclosedFit committedFit width
  · rw [← columns.words_first]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  · rw [← columns.words_commitments]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  · rw [← columns.words_responses]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  · rw [← columns.words_openingsAndChallenge]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩

/-- Keep the source CD7 metadata alongside the original decoded CD5 columns. -/
def rows {L : Nat} (columns : BbsSourceColumns undisclosed committed)
    (generators : Socket.SigGens BlsG1 L) (pedersen : Socket.PedGens BlsG1) (domain : Nat)
    (disclosed : List (Fin L × Nat)) (indexes : Fin committed → Fin L) (header : Octets) :
    CD7SourceRows BlsG1 L undisclosed committed :=
  ⟨generators, pedersen, domain, disclosed, indexes, columns.words, header⟩

end BbsSourceColumns

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
variable {limbs committed L : Nat}

/-- Install the interpreted original CD5 columns and two source-level checks
in the registered suite's accepted projection. The address and numeric XMD
word use the same public table that supplied the original source check. -/
noncomputable def acceptedBbsProjection (base : BbsEphRequest limbs committed L)
    (pair : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 issuer : BlsG2)
    (table : ByteArray → BindingDigest) (credential : PresentationCredential)
    (columns : BbsSourceColumns (L - credential.disclosed.length) committed)
    (generators : Socket.SigGens BlsG1 L) (pedersen : Socket.PedGens BlsG1) (domain : Nat)
    (disclosed : List (Fin L × Nat)) (indexes : Fin committed → Fin L) (header address : Octets)
    (original : columns.frame = credential.bbsProof)
    (first : ∀ p ∈ columns.first, p ≠ 0)
    (commitments : ∀ p ∈ columns.commitments, p ≠ 0)
    (responses : ∀ x ∈ columns.responses, 0 < x ∧ x < blsOrder)
    (openings : ∀ x ∈ columns.openingsAndChallenge, 0 < x ∧ x < blsOrder)
    (disclosures : ∀ p ∈ disclosed, p.2 < blsOrder)
    (pairingOk : pair columns.abar issuer + pair columns.bbar (-bp2) = 0)
    (preimage : RegisteredCurveSuite.arithmetic.challengePreimage serializeG1
      ((columns.rows generators pedersen domain disclosed indexes header).inputs 0) = address)
    (challenge : sourceFixedExpand (fun key => table (bytes key)) address bbsChallengeDst % blsOrder =
      columns.challenge) :
    let fixed := primitives base pair bp2 issuer
    AcceptedBbsSourceProjection fixed.suite.arithmetic fixed.suite.e1Octets fixed.decoder fixed.suite.pairing
      fixed.issuer table credential L committed := by
  refine ⟨columns.rows generators pedersen domain disclosed indexes header, columns.words_frame.trans original,
    ?_, ?_, ?_, ?_, disclosures, pairingOk, ?_⟩
  · intro i
    apply BbsSourceColumns.readSourcePoint
    apply first
    rw [← columns.words_first]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  · intro i
    apply BbsSourceColumns.readSourcePoint
    apply commitments
    rw [← columns.words_commitments]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  · intro i
    apply responses
    rw [← columns.words_responses]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  · intro i
    apply openings
    rw [← columns.words_openingsAndChallenge]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  · change sourceFixedExpand (fun key => table (bytes key))
      (RegisteredCurveSuite.arithmetic.challengePreimage serializeG1
        ((columns.rows generators pedersen domain disclosed indexes header).inputs 0)) bbsChallengeDst %
      blsOrder = columns.words.openingsAndChallenge (Fin.last committed)
    rw [preimage, columns.words_challenge]
    exact challenge

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves.acceptedBbsProjection
