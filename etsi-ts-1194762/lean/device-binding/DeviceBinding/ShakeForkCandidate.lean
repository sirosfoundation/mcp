-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.P256Order
import DeviceBinding.ShakeForkChord
import DeviceBinding.LocalExtraction
import DeviceBinding.ExecutableVerification

/-! # A candidate signature from the scalar-multiplication bits

Each candidate uses the original nonce point and the two responses' scalar
fields at a changed bit. The local search checks all the changed rounds
until a signature verifies at the original nonce point.
-/

namespace DeviceBinding

set_option exponentiation.threshold 1024

/-- The candidate for one opposite-bit round, ordered by bit zero then bit one. -/
def smBitForkCandidate (K : P256Point) (originalBit : Bool) (original replay : Nat) :
    P256Scalar × P256Scalar :=
  let r := p256XModOrder K
  let difference : P256Scalar := if originalBit then (replay : P256Scalar) - original else
    (original : P256Scalar) - replay
  (r, difference * r)

/-- A successful candidate verifies with the given digest and reconstructs K. -/
def SMBitForkCandidateValid (order : ∀ Q : P256Point, p256Order • Q = 0)
    (Q K : P256Point) (digest : P256Scalar) (signature : P256Scalar × P256Scalar) : Prop :=
  let _ := p256ScalarModule order
  SignatureValid p256XModOrder p256Generator Q digest signature.1 signature.2 ∧
    (digest / signature.2) • p256Generator + (signature.1 / signature.2) • Q = K

private def smBitForkCandidateDecision (order : ∀ Q : P256Point, p256Order • Q = 0)
    (Q K : P256Point) (digest : P256Scalar) (signature : P256Scalar × P256Scalar) :
    Decidable (SMBitForkCandidateValid order Q K digest signature) := by
  letI := p256PointDecidableEq
  unfold SMBitForkCandidateValid SignatureValid
  infer_instance

private def testChangedRounds (candidate : SMRound → P256Scalar × P256Scalar)
    (changed : SMRound → Bool) (accepts : P256Scalar × P256Scalar → Bool) :
    List SMRound → Option (P256Scalar × P256Scalar) × Nat
  | [] => (none, 0)
  | i :: rest =>
    if changed i then
      let signature := candidate i
      if accepts signature then (some signature, 1)
      else
        let next := testChangedRounds candidate changed accepts rest
        (next.1, next.2 + 1)
    else testChangedRounds candidate changed accepts rest

private theorem testChangedRounds_spec (candidate : SMRound → P256Scalar × P256Scalar)
    (changed : SMRound → Bool) (accepts : P256Scalar × P256Scalar → Bool) (rounds : List SMRound) :
    let result := testChangedRounds candidate changed accepts rounds
    result.2 ≤ rounds.length ∧
      (∀ signature, result.1 = some signature → accepts signature = true) ∧
      ((∃ i ∈ rounds, changed i = true ∧ accepts (candidate i) = true) →
        ∃ signature, result.1 = some signature) := by
  induction rounds with
  | nil => simp [testChangedRounds]
  | cons i rest ih =>
    change (testChangedRounds candidate changed accepts rest).2 ≤ rest.length ∧ _ at ih
    cases changedAt : changed i
    · simpa [testChangedRounds, changedAt, List.length_cons] using
        (show (testChangedRounds candidate changed accepts rest).2 ≤ rest.length + 1 ∧ _ ∧ _ from
          ⟨ih.1.trans (Nat.le_succ _), ih.2⟩)
    · cases acceptedAt : accepts (candidate i)
      · simpa [testChangedRounds, changedAt, acceptedAt, List.length_cons] using
          (show (testChangedRounds candidate changed accepts rest).2 + 1 ≤ rest.length + 1 ∧ _ ∧ _ from
            ⟨Nat.succ_le_succ ih.1, ih.2⟩)
      · simp [testChangedRounds, changedAt, acceptedAt]

/-- Scan at most once through the protocol's 128 rounds. The second result
counts signature checks. This executable function takes a supplied digest
representative and has no signer or hash interface. -/
def smBitForkSearch (order : ∀ Q : P256Point, p256Order • Q = 0) (Q K : P256Point)
    (digest : P256Scalar) (left right : SMRound → Bool) (original replay : SMRound → Nat) :
    Option (P256Scalar × P256Scalar) × Nat :=
  testChangedRounds (fun i => smBitForkCandidate K (left i) (original i) (replay i))
    (fun i => left i != right i)
    (fun signature => @decide _ (smBitForkCandidateDecision order Q K digest signature)) (List.finRange 128)

/-- One successful changed round suffices for the executable search to find
a signature valid at the exact original point. It performs at most 128 tests. -/
theorem smBitForkSearch_spec (order : ∀ Q : P256Point, p256Order • Q = 0) (Q K : P256Point)
    (digest : P256Scalar) (left right : SMRound → Bool) (original replay : SMRound → Nat) :
    let result := smBitForkSearch order Q K digest left right original replay
    result.2 ≤ 128 ∧ (∀ signature, result.1 = some signature → SMBitForkCandidateValid order Q K digest signature) ∧
      ((∃ i, left i ≠ right i ∧
          SMBitForkCandidateValid order Q K digest (smBitForkCandidate K (left i) (original i) (replay i))) →
        ∃ signature, result.1 = some signature ∧ SMBitForkCandidateValid order Q K digest signature) := by
  have h := testChangedRounds_spec (fun i => smBitForkCandidate K (left i) (original i) (replay i))
    (fun i => left i != right i)
    (fun signature => @decide _ (smBitForkCandidateDecision order Q K digest signature)) (List.finRange 128)
  have sound signature hs := @of_decide_eq_true _
    (smBitForkCandidateDecision order Q K digest signature) (h.2.1 signature hs)
  refine ⟨by simpa only [smBitForkSearch, List.length_finRange] using h.1, sound, ?_⟩
  rintro ⟨i, different, valid⟩
  have changed : (left i != right i) = true := by simpa using different
  obtain ⟨signature, found⟩ := h.2.2
    ⟨i, List.mem_finRange i, changed, @decide_eq_true _ (smBitForkCandidateDecision order Q K digest _) valid⟩
  exact ⟨signature, found, sound signature found⟩

variable {Tom : Type} [AddCommGroup Tom] [Module TomScalar Tom]

/-- Alternative accepted openings of the same selected coordinate commitments
give the same scalar multiplier, or a pair with different coordinates opening
one Tom-256 commitment. The PA challenges can be arbitrary. -/
theorem SMRoundVerify.alpha_eq_or_collision
    (order : ∀ Q : P256Point, p256Order • Q = 0)
    {GT HT : Tom} {K : P256Point} {C_W : Tom × Tom} {first : SMFirst Tom}
    {bit : Nat} {e e' : TomScalar} {reply reply' : SMResponse TomScalar}
    (accept : let _ := p256ScalarModule order
      SMRoundVerify (N := P256Scalar) GT HT p256Coordinates K C_W first bit e reply)
    (accept' : let _ := p256ScalarModule order
      SMRoundVerify (N := P256Scalar) GT HT p256Coordinates K C_W first bit e' reply') :
    (reply.alpha : P256Scalar) = (reply'.alpha : P256Scalar) ∨ ∃ col, ValidTomCollision GT HT col := by
  let _ := p256ScalarModule order
  let U := (reply.alpha : P256Scalar) • K
  let U' := (reply'.alpha : P256Scalar) • K
  by_cases same : p256Coordinates U = p256Coordinates U'
  · have samePoint : U = U' :=
      p256AffineChordModel.finite_injective accept.pointNonidentity accept'.pointNonidentity same
    exact Or.inl (smul_left_injective P256Scalar accept.base_nonidentity samePoint)
  · have openings := accept.openingCheck.trans accept'.openingCheck.symm
    by_cases sameX : (p256Coordinates U).1 = (p256Coordinates U').1
    · have diffY : (p256Coordinates U).2 ≠ (p256Coordinates U').2 :=
        fun sameY => same (Prod.ext sameX sameY)
      exact Or.inr ⟨⟨((p256Coordinates U).2, reply.blindings.2),
        ((p256Coordinates U').2, reply'.blindings.2)⟩,
        fun eq => diffY (congrArg (Prod.fst : TomScalar × TomScalar → TomScalar) eq),
        congrArg Prod.snd openings⟩
    · refine Or.inr ⟨⟨((p256Coordinates U).1, reply.blindings.1),
        ((p256Coordinates U').1, reply'.blindings.1)⟩, ?_, congrArg Prod.fst openings⟩
      intro eq
      have eqCoord := congrArg (Prod.fst : TomScalar × TomScalar → TomScalar) eq
      exact sameX eqCoord

variable {G1 : Type} [AddCommGroup G1] [Module BLSScalar G1]
variable {order : ∀ Q : P256Point, p256Order • Q = 0} {messageHash : ByteArray → P256Scalar}
variable {Y0 Y1 : G1} {GT HT : Tom} {cfg : TransferConfig} {stmt : PublicStatement G1} {profile : Profile}
variable {first : DeviceAnnouncements G1 Tom stmt.commitments.length cfg.reps}
variable {c c' : ChallengeWords profile stmt.commitments.length cfg.reps cfg.bc}
variable {a b : DeviceResponses stmt.commitments.length cfg.reps}

/-- The candidate is the fully compatible extractor's signature when both
select the same round and its original and replay alpha values agree. -/
theorem smBitForkCandidate_eq_parsed
    (accept : ParsedDeviceVerify order messageHash Y0 Y1 GT HT cfg stmt first c a)
    (compat : Compatible c c')
    (issued : IsDeviceEncoding stmt.limbBits
      (((transferFamily compat.2.2.1 a b).map TransferOpenings.blsPair).map fun op => op.1.val))
    (replayAlpha : Nat)
    (sameAlpha : (replayAlpha : P256Scalar) =
      ((b.sm (smForkIndex compat.2.2.2)).alpha : P256Scalar)) :
    let i := smForkIndex compat.2.2.2
    smBitForkCandidate first.noncePoint (c.smBit i) (a.sm i).alpha replayAlpha =
      (parsedExtractionData accept b compat issued).signature := by
  simp only [smBitForkCandidate, parsedExtractionData]
  cases bit : c.smBit (smForkIndex compat.2.2.2) <;>
    simp [smExtractionData, bit, smRoundExtractionData, sameAlpha]

/-- An accepted SHAKE-bit replay can replace the selected SM response of a
fully compatible reference transcript. If the round agrees, the candidate
equals the reference signature or the two replay openings give a Tom collision. -/
theorem smBitForkCandidate_eq_parsed_or_collision
    (accept : ParsedDeviceVerify order messageHash Y0 Y1 GT HT cfg stmt first c a)
    (reference : ParsedDeviceVerify order messageHash Y0 Y1 GT HT cfg stmt first c' b)
    (compat : Compatible c c')
    (issued : IsDeviceEncoding stmt.limbBits
      (((transferFamily compat.2.2.1 a b).map TransferOpenings.blsPair).map fun op => op.1.val))
    (replayBit : Bool) (replay : SMResponse TomScalar)
    (differs : c.smBit (smForkIndex compat.2.2.2) ≠ replayBit)
    (replayPA : TomScalar)
    (replayAccept : let _ := p256ScalarModule order
      let i := smForkIndex compat.2.2.2
      SMRoundVerify (N := P256Scalar) GT HT p256Coordinates first.noncePoint first.linkedPoint
        (first.sm i) replayBit.toNat replayPA replay) :
    let i := smForkIndex compat.2.2.2
    smBitForkCandidate first.noncePoint (c.smBit i) (a.sm i).alpha replay.alpha =
      (parsedExtractionData accept b compat issued).signature ∨ ∃ col, ValidTomCollision GT HT col := by
  let _ := p256ScalarModule order
  let i := smForkIndex compat.2.2.2
  have referenceBit : c.smBit i ≠ c'.smBit i := (Fin.find_spec compat.2.2.2).1
  have opposite_unique (x y z : Bool) (hy : x ≠ y) (hz : x ≠ z) : y = z := by
    cases x <;> cases y <;> cases z <;> simp_all
  have sameBit : replayBit = c'.smBit i := opposite_unique _ _ _ differs referenceBit
  have atRound : SMRoundVerify (N := P256Scalar) GT HT p256Coordinates first.noncePoint first.linkedPoint
      (first.sm i) (c'.smBit i).toNat replayPA replay := by
    simpa only [sameBit, i] using replayAccept
  rcases SMRoundVerify.alpha_eq_or_collision order atRound (reference.smChecks i) with eq | collision
  · exact Or.inl (smBitForkCandidate_eq_parsed accept compat issued _ eq)
  · exact Or.inr collision

section CertifiedRound

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

/-- At one changed bit, check the physical responses against the same announced
round and certify its point-addition equation at two distinct challenges.
The existing bounded search then returns a valid signature at the original
nonce point, or its supporting data contain a specific pair of conflicting
Tom openings in the existing finite list. The auxiliary PA responses are
used only for that list and the proof, never as inputs to the public search. -/
theorem smBitForkSearch_certified_round {GT HT : Tom} {Q K W : P256Point} {h : P256Scalar}
    {C_W : Tom × Tom} {ann : SMFirst Tom} {rho : TomScalar × TomScalar}
    (left right : SMRound → Bool) (orig child : SMRound → SMResponse TomScalar)
    (i : SMRound) (changed : left i ≠ right i)
    {e0 e1 cert0 cert1 : TomScalar} (pa0 pa1 : PAResponse TomScalar)
    (h0 : SMRoundVerify (N := P256Scalar) GT HT p256Coordinates K C_W ann 0 e0
      (if left i then child i else orig i))
    (h1 : SMRoundVerify (N := P256Scalar) GT HT p256Coordinates K C_W ann 1 e1
      (if left i then orig i else child i))
    (hpa0 : PAVerify GT HT (ann.paCommitments C_W) ann.pa cert0 pa0)
    (hpa1 : PAVerify GT HT (ann.paCommitments C_W) ann.pa cert1 pa1)
    (distinct : cert0 ≠ cert1) (hW : W ≠ 0) (hr : p256XModOrder K ≠ 0)
    (link : Q + (h / p256XModOrder K) • p256Generator = W)
    (opening : tomCommitPoint GT HT (p256Coordinates W) rho = C_W) :
    let r0 := if left i then child i else orig i
    let r1 := if left i then orig i else child i
    let search := smBitForkSearch p256_order_annihilates Q K h left right
      (fun j => (orig j).alpha) (fun j => (child j).alpha)
    (∃ sig, search.1 = some sig ∧ SMBitForkCandidateValid p256_order_annihilates Q K h sig) ∨
      ∃ col ∈ (smRoundExtractionData p256_order_annihilates K W rho cert0 cert1
        { r0 with pa := pa0 } { r1 with pa := pa1 }).collisions, ValidTomCollision GT HT col := by
  dsimp only
  rcases smExtract_chord_of_pa_pair p256AffineChordModel h0 h1 hpa0 hpa1 distinct
    (by decide : (3 : TomScalar) ≠ 0) hW opening with chord | ⟨pair, member, collision⟩
  · have sig := recoveredSignatureValid p256XModOrder h0.base_nonidentity hW hr link chord
    have point := recoveredSignaturePoint p256XModOrder hW hr link chord
    left
    apply (smBitForkSearch_spec p256_order_annihilates Q K h left right _ _).2.2
    refine ⟨i, changed, ?_⟩
    cases bit : left i <;>
      simpa only [smBitForkCandidate, SMBitForkCandidateValid, bit, Bool.false_eq_true,
        ite_false, ite_true] using And.intro sig point
  · exact Or.inr ⟨⟨pair.1, pair.2⟩, List.mem_map.mpr ⟨pair, member, rfl⟩,
      (fun eq => collision.1 (congrArg Prod.fst eq)), collision.2⟩

end CertifiedRound

end DeviceBinding
