-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningTarget

/-! # Certifying the linked point for a SHAKE bit fork

An auxiliary pair can identify the original linked commitment using just the
transfer and link challenge differences. Enrollment supplies canonical curve
coordinates for the signed limbs. The pair need not fork the on-curve check
or the scalar-multiplication rounds. Both responses still pass the verifier.
-/

namespace DeviceBinding

variable {G1 Tom : Type} [AddCommGroup G1] [Module BLSScalar G1]
  [AddCommGroup Tom] [Module TomScalar Tom]
  {order : ∀ Q : P256Point, p256Order • Q = 0} {messageHash : ByteArray → P256Scalar}
  {Y0 Y1 : G1} {GT HT : Tom} {cfg : TransferConfig} {stmt : PublicStatement G1} {profile : Profile}
  {first : DeviceAnnouncements G1 Tom stmt.commitments.length cfg.reps}
  {c c' : ChallengeWords profile stmt.commitments.length cfg.reps cfg.bc}
  {a b : DeviceResponses stmt.commitments.length cfg.reps}

/-- The output opening and the list of possible binding collisions are computed
from the two replies and the public enrolled key. -/
theorem linkedPoint_of_transfer_link_fork
    (ha : ParsedDeviceVerify order messageHash Y0 Y1 GT HT cfg stmt first c a)
    (hb : ParsedDeviceVerify order messageHash Y0 Y1 GT HT cfg stmt first c' b)
    (forks : TransferForks c c') (linkDiff : fieldChallenge c.link ≠ fieldChallenge c'.link)
    (Q : P256Point)
    (issued : IsDeviceEncoding stmt.limbBits
      (((transferFamily forks a b).map TransferOpenings.blsPair).map fun op => op.1.val))
    (enrolled : p256CanonicalCoordinates Q = some (keyXY stmt.limbBits
      (((transferFamily forks a b).map TransferOpenings.blsPair).map fun op => op.1.val))) :
    let limbs := (transferFamily forks a b).map TransferOpenings.tomLimb
    let rho := transferFoldedBlindings cfg.bx (first.limbCommitments.length / 2) limbs
    let H := deviceH order (messageHash stmt.message) first.noncePoint
    let w := paExtract (fieldChallenge c.link : TomScalar) (fieldChallenge c'.link : TomScalar) a.link b.link
    let o := paCoordinateOpenings w ((p256Coordinates Q).2, rho.2)
    let expected := linkAnchoredOpenings (p256Coordinates Q) (p256Coordinates H) rho o
    ((Q + H) ≠ 0 ∧ tomCommitPoint GT HT (p256Coordinates (Q + H)) (o.sX.2, o.sY.2) = first.linkedPoint) ∨
      ∃ pair ∈ (w.u1Left, w.u1Right) :: o.comparisons expected,
        TomBindingCollision GT HT pair.1 pair.2 := by
  let _ : Module P256Scalar P256Point := p256ScalarModule order
  have hxy := extractedCoordinates_eq (b := b) ha forks
  have tomOpens := transferFamily_tomOpens ha hb forks issued
  have folded := foldTransfer_toCanonicalP256 cfg.bx GT HT tomOpens
    (by rw [hxy]; exact issued.2.2.2.1) (by rw [hxy]; exact issued.2.2.2.2.1)
    (by rw [hxy]; exact issued.2.2.2.2.2)
  obtain ⟨finite, coords, opens⟩ := folded
  have same := p256CanonicalCoordinates_injective (coords.trans ((congrArg some hxy).trans enrolled.symm))
  rw [same] at finite opens
  have nonzero : deviceH order (messageHash stmt.message) first.noncePoint ≠ 0 :=
    smul_ne_zero (div_ne_zero ha.messageHashNonzero ha.nonceXNonzero) p256Generator_ne_zero
  exact linkExtract_chord p256AffineChordModel finite nonzero opens ha.linkCheck hb.linkCheck
    (tomCast_ne_of_lt (fieldChallenge_lt_tomOrder c.link) (fieldChallenge_lt_tomOrder c'.link) linkDiff)
    (by decide)

end DeviceBinding
