-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ShakeForkCandidate
import DeviceBinding.ShakeForkLink
import DeviceBinding.CanonicalSigningTarget

/-! # The signature search on three accepted parsed transcripts

Only the original and the physical SHAKE replay enter the public search.
A third transcript certifies transfer and link openings and, when needed,
the separate point-addition challenge at the changed bit.
-/

namespace DeviceBinding

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {G1 Tom : Type} [AddCommGroup G1] [Module BLSScalar G1]
  [AddCommGroup Tom] [Module TomScalar Tom]
  {messageHash : ByteArray → P256Scalar} {Y0 Y1 : G1} {GT HT : Tom} {cfg : TransferConfig}
  {stmt : PublicStatement G1} {profile : Profile}
  {first : DeviceAnnouncements G1 Tom stmt.commitments.length cfg.reps}
  {c replay aux : ChallengeWords profile stmt.commitments.length cfg.reps cfg.bc}
  {a b cert : DeviceResponses stmt.commitments.length cfg.reps}

/-- Link and scalar-multiplication commitment openings read from the selected responses. -/
def parsedTomOpeningLists (messageHash : ByteArray → P256Scalar)
    (first : DeviceAnnouncements G1 Tom stmt.commitments.length cfg.reps)
    (c replay aux : ChallengeWords profile stmt.commitments.length cfg.reps cfg.bc)
    (a b cert : DeviceResponses stmt.commitments.length cfg.reps)
    (forks : TransferForks c aux) (i : SMRound) (Q : P256Point) :
    List ((TomScalar × TomScalar) × (TomScalar × TomScalar)) × List (BindingCollision TomScalar) :=
  let K := first.noncePoint
  let h := messageHash stmt.message
  let H := deviceH p256_order_annihilates h K
  let rho := transferFoldedBlindings cfg.bx (first.limbCommitments.length / 2)
    ((transferFamily forks a cert).map TransferOpenings.tomLimb)
  let w := paExtract (fieldChallenge c.link : TomScalar) (fieldChallenge aux.link : TomScalar) a.link cert.link
  let o := paCoordinateOpenings w ((p256Coordinates Q).2, rho.2)
  let expected := linkAnchoredOpenings (p256Coordinates Q) (p256Coordinates H) rho o
  let byPhysical := paChallenge c i ≠ paChallenge replay i
  let other := if byPhysical then b.sm i else cert.sm i
  let otherE : TomScalar := if byPhysical then paChallenge replay i else paChallenge aux i
  let r0 := if c.smBit i then b.sm i else a.sm i
  let r1 := if c.smBit i then a.sm i else b.sm i
  let sm := smRoundExtractionData p256_order_annihilates K (Q + H) (o.sX.2, o.sY.2)
    (paChallenge c i) otherE {r0 with pa := (a.sm i).pa} {r1 with pa := other.pa}
  ((w.u1Left, w.u1Right) :: o.comparisons expected, sm.collisions)

/-- The two physical responses determine the signature. The auxiliary
response contributes only to the two finite lists of possible Tom collisions. -/
def ParsedRecoveryOutcome (messageHash : ByteArray → P256Scalar) (GT HT : Tom)
    (first : DeviceAnnouncements G1 Tom stmt.commitments.length cfg.reps)
    (c replay aux : ChallengeWords profile stmt.commitments.length cfg.reps cfg.bc)
    (a b cert : DeviceResponses stmt.commitments.length cfg.reps)
    (forks : TransferForks c aux) (i : SMRound) (Q : P256Point) : Prop :=
    let openings := parsedTomOpeningLists (stmt := stmt) (cfg := cfg) messageHash first c replay aux a b cert forks i Q
    let K := first.noncePoint
    let h := messageHash stmt.message
    let search := smBitForkSearch p256_order_annihilates Q K h c.smBit replay.smBit
      (fun j => (a.sm j).alpha) (fun j => (b.sm j).alpha)
    (∃ sig, search.1 = some sig ∧ SMBitForkCandidateValid p256_order_annihilates Q K h sig) ∨
      (∃ pair ∈ openings.1, TomBindingCollision GT HT pair.1 pair.2) ∨
        ∃ col ∈ openings.2, ValidTomCollision GT HT col

/-- From actual accepted responses, the public search recovers a signature at
the original point or one of the enumerated pairs breaks commitment binding.
The alternative PA challenge can come from either replay. -/
theorem smBitForkSearch_of_parsed
    (original : ParsedDeviceVerify p256_order_annihilates messageHash Y0 Y1 GT HT cfg stmt first c a)
    (physical : ParsedDeviceVerify p256_order_annihilates messageHash Y0 Y1 GT HT cfg stmt first replay b)
    (auxiliary : ParsedDeviceVerify p256_order_annihilates messageHash Y0 Y1 GT HT cfg stmt first aux cert)
    (forks : TransferForks c aux) (linkDiff : fieldChallenge c.link ≠ fieldChallenge aux.link)
    (i : SMRound) (changed : c.smBit i ≠ replay.smBit i)
    (paDiff : paChallenge c i ≠ paChallenge replay i ∨ paChallenge c i ≠ paChallenge aux i)
    (Q : P256Point)
    (issued : IsDeviceEncoding stmt.limbBits
      (((transferFamily forks a cert).map TransferOpenings.blsPair).map fun op => op.1.val))
    (enrolled : p256CanonicalCoordinates Q = some (keyXY stmt.limbBits
      (((transferFamily forks a cert).map TransferOpenings.blsPair).map fun op => op.1.val))) :
    ParsedRecoveryOutcome (stmt := stmt) (cfg := cfg) messageHash GT HT first c replay aux a b cert forks i Q := by
  dsimp only [ParsedRecoveryOutcome, parsedTomOpeningLists]
  rcases linkedPoint_of_transfer_link_fork original auxiliary forks linkDiff Q issued enrolled with
    ⟨finite, opening⟩ | collision
  swap
  · exact Or.inr (Or.inl collision)
  let e (b : Bool) : TomScalar := if b then paChallenge replay i else paChallenge c i
  have zero : SMRoundVerify (N := P256Scalar) GT HT p256Coordinates first.noncePoint first.linkedPoint
      (first.sm i) 0 (e (c.smBit i)) (if c.smBit i then b.sm i else a.sm i) := by
    cases l : c.smBit i <;> cases r : replay.smBit i
    · exact (changed (l.trans r.symm)).elim
    · simpa [e, l] using original.smChecks i
    · simpa [e, l, r] using physical.smChecks i
    · exact (changed (l.trans r.symm)).elim
  have one : SMRoundVerify (N := P256Scalar) GT HT p256Coordinates first.noncePoint first.linkedPoint
      (first.sm i) 1 (e (!(c.smBit i))) (if c.smBit i then a.sm i else b.sm i) := by
    cases l : c.smBit i <;> cases r : replay.smBit i
    · exact (changed (l.trans r.symm)).elim
    · simpa [e, l, r] using physical.smChecks i
    · simpa [e, l] using original.smChecks i
    · exact (changed (l.trans r.symm)).elim
  by_cases usePhysical : paChallenge c i ≠ paChallenge replay i
  · simp only [ite_eq_left usePhysical]
    have diff := tomCast_ne_of_lt (paChallenge_lt_tomOrder c i) (paChallenge_lt_tomOrder replay i) usePhysical
    exact (smBitForkSearch_certified_round c.smBit replay.smBit a.sm b.sm i changed _ _ zero one
      (original.smChecks i).paCheck (physical.smChecks i).paCheck diff finite original.nonceXNonzero rfl opening).imp_right Or.inr
  · simp only [ite_eq_right usePhysical]
    have diff := tomCast_ne_of_lt (paChallenge_lt_tomOrder c i) (paChallenge_lt_tomOrder aux i)
      (paDiff.resolve_left usePhysical)
    exact (smBitForkSearch_certified_round c.smBit replay.smBit a.sm b.sm i changed _ _ zero one
      (original.smChecks i).paCheck (auxiliary.smChecks i).paCheck diff finite original.nonceXNonzero rfl opening).imp_right Or.inr

/-- Feed the openings supplied by the BBS core into the local theorem.
If the auxiliary transfer witnesses disagree with the enrolled openings,
the two explicitly paired openings break BLS commitment binding. -/
theorem smBitForkSearch_at_enrollment
    (pg : Socket.PedGens G1)
    (original : ParsedDeviceVerify p256_order_annihilates messageHash pg.Y0 pg.Y1 GT HT cfg stmt first c a)
    (physical : ParsedDeviceVerify p256_order_annihilates messageHash pg.Y0 pg.Y1 GT HT cfg stmt first replay b)
    (auxiliary : ParsedDeviceVerify p256_order_annihilates messageHash pg.Y0 pg.Y1 GT HT cfg stmt first aux cert)
    (forks : TransferForks c aux) (linkDiff : fieldChallenge c.link ≠ fieldChallenge aux.link)
    (i : SMRound) (changed : c.smBit i ≠ replay.smBit i)
    (paDiff : paChallenge c i ≠ paChallenge replay i ∨ paChallenge c i ≠ paChallenge aux i)
    (Q : P256Point) (enrollment : DeviceEnrollment stmt.limbBits Q) (core : DeviceOpenings)
    (opens : List.Forall₂ (Socket.Opens pg) stmt.commitments core)
    (values : core.map (fun op => op.1.val) = enrollment.issuedLimbs) :
    ParsedRecoveryOutcome (stmt := stmt) (cfg := cfg) messageHash GT HT first c replay aux a b cert forks i Q ∨
      ∃ x y, (x, y) ∈ ((transferFamily forks a cert).map TransferOpenings.blsPair).zip core ∧
        Socket.PedRel pg x y := by
  let ops := (transferFamily forks a cert).map TransferOpenings.blsPair
  have extracted : List.Forall₂ (Socket.Opens pg) stmt.commitments ops :=
    transferFamily_blsOpens original auxiliary forks
  by_cases mismatch : ∃ x y, (x, y) ∈ ops.zip core ∧ x ≠ y
  · obtain ⟨x, y, member, different⟩ := mismatch
    obtain ⟨D, hx, hy⟩ := Socket.zip_opens_same extracted opens x y member
    exact Or.inr ⟨x, y, member, Socket.pedRel_of_opens hx hy different⟩
  · push Not at mismatch
    have same := Socket.eq_of_zip_eq (extracted.length_eq.symm.trans opens.length_eq) mismatch
    have actual : ops.map (fun op => op.1.val) = enrollment.issuedLimbs := same ▸ values
    exact Or.inl (smBitForkSearch_of_parsed original physical auxiliary forks linkDiff i changed paDiff Q
      (actual.symm ▸ enrollment.issued) (actual.symm ▸ enrollment.publicPoint))

end DeviceBinding
