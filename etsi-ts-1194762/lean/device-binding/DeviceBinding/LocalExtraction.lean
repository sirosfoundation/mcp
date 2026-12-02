-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
module

public import DeviceBinding.TransferFamily

/-! # Local extraction from two compatible device transcripts

The pair retains one parsed statement and one set of announcements. Transfer
extracts openings of the ordered BBS view. Under the issuance predicate, the
Tom openings fold to exactly the enrolled P-256 point. The on-curve, link and
scalar-multiplication equations give the ECDSA witness or identify two concrete
openings of the same Tom-256 commitment.
-/

@[expose] public section

namespace DeviceBinding

variable {G1 Tom : Type} [AddCommGroup G1] [Module BLSScalar G1]
  [AddCommGroup Tom] [Module TomScalar Tom]

def ValidTomCollision (GT HT : Tom) (collision : BindingCollision TomScalar) : Prop :=
  collision.first ≠ collision.second ∧ tomCommit GT HT collision.first = tomCommit GT HT collision.second

def ParsedDeviceSignature (order : ∀ Q : P256Point, p256Order • Q = 0)
    (messageHash : ByteArray → P256Scalar) (stmt : PublicStatement G1)
    (openings : List (BLSScalar × BLSScalar)) (sig : P256Scalar × P256Scalar) : Prop :=
  let _ : Module P256Scalar P256Point := p256ScalarModule order
  ∃ Q : P256Point, Q ≠ 0 ∧
    p256CanonicalCoordinates Q = some (keyXY stmt.limbBits (openings.map fun op => op.1.val)) ∧
    SignatureValid p256XModOrder p256Generator Q (messageHash stmt.message) sig.1 sig.2

private theorem collisionOfDifferentValues {GT HT : Tom} {first second : TomScalar × TomScalar}
    (h : TomBindingCollision GT HT first second) : ValidTomCollision GT HT ⟨first, second⟩ :=
  ⟨fun eq => h.1 (congrArg Prod.fst eq), h.2⟩

private theorem deviceH_ne_zero {order : ∀ Q : P256Point, p256Order • Q = 0}
    {h : P256Scalar} {K : P256Point} (hh : h ≠ 0) (hr : p256XModOrder K ≠ 0) :
    deviceH order h K ≠ 0 := by
  let _ : Module P256Scalar P256Point := p256ScalarModule order
  exact smul_ne_zero (div_ne_zero hh hr) p256Generator_ne_zero

private theorem onCurve_matches_or_collision {GT HT : Tom} {C : Tom × Tom} {xy rho : TomScalar × TomScalar}
    {first : OnCurve.First Tom} {e e' : TomScalar} {z z' : Fin 8 → TomScalar}
    (he : e ≠ e') (ha : OnCurve.Verify GT HT C.1 C.2 p256B first e z)
    (hb : OnCurve.Verify GT HT C.1 C.2 p256B first e' z')
    (hC : tomCommitPoint GT HT xy rho = C) :
    let w := OnCurve.extract p256B e e' z z'
    ((w.x, w.rx) = (xy.1, rho.1) ∧ (w.y, w.ry) = (xy.2, rho.2) ∧
      w.y ^ 2 = w.x ^ 3 - 3 * w.x + p256B) ∨ ∃ col, ValidTomCollision GT HT col := by
  let w := OnCurve.extract p256B e e' z z'
  have h := OnCurve.extract_openings he ha hb
  have hx : tomCommit GT HT (w.x, w.rx) = C.1 := h.1
  have hy : tomCommit GT HT (w.y, w.ry) = C.2 := h.2.1
  have hx' : tomCommit GT HT (xy.1, rho.1) = C.1 := congrArg Prod.fst hC
  have hy' : tomCommit GT HT (xy.2, rho.2) = C.2 := congrArg Prod.snd hC
  by_cases hxEq : (w.x, w.rx) = (xy.1, rho.1)
  · by_cases hyEq : (w.y, w.ry) = (xy.2, rho.2)
    · rcases OnCurve.curve_or_binding he ha hb with onCurve | collision
      · exact Or.inl ⟨hxEq, hyEq, onCurve⟩
      · exact Or.inr ⟨⟨w.residualOpening, w.zeroOpening⟩, collision⟩
    · exact Or.inr ⟨⟨(w.y, w.ry), (xy.2, rho.2)⟩, hyEq, hy.trans hy'.symm⟩
  · exact Or.inr ⟨⟨(w.x, w.rx), (xy.1, rho.1)⟩, hxEq, hx.trans hx'.symm⟩

variable {order : ∀ Q : P256Point, p256Order • Q = 0} {messageHash : ByteArray → P256Scalar}
  {Y0 Y1 : G1} {GT HT : Tom} {cfg : TransferConfig} {stmt : PublicStatement G1} {profile : Profile}
  {first : DeviceAnnouncements G1 Tom stmt.commitments.length cfg.reps}
  {c c' : ChallengeWords profile stmt.commitments.length cfg.reps cfg.bc}
  {a b : DeviceResponses stmt.commitments.length cfg.reps}

private theorem smGroup_or_collision
    (ha : ParsedDeviceVerify order messageHash Y0 Y1 GT HT cfg stmt first c a)
    (hb : ParsedDeviceVerify order messageHash Y0 Y1 GT HT cfg stmt first c' b)
    (fork : SMFork c c') {W : P256Point} {rho : TomScalar × TomScalar} (hW : W ≠ 0)
    (hOpen : tomCommitPoint GT HT (p256Coordinates W) rho = first.linkedPoint) :
    let _ : Module P256Scalar P256Point := p256ScalarModule order
    (∃ alpha₀ alpha₁ : P256Scalar, W + alpha₁ • first.noncePoint = alpha₀ • first.noncePoint) ∨
      ∃ col, ValidTomCollision GT HT col := by
  let _ : Module P256Scalar P256Point := p256ScalarModule order
  obtain ⟨i, hBit, hPA⟩ := fork
  have hPA' := tomCast_ne_of_lt (paChallenge_lt_tomOrder c i) (paChallenge_lt_tomOrder c' i) hPA
  have hThree : (3 : TomScalar) ≠ 0 := by decide
  have combine {e0 e1 : TomScalar} {r0 r1 : SMResponse TomScalar}
      (h0 : SMRoundVerify (N := P256Scalar) GT HT p256Coordinates first.noncePoint first.linkedPoint
        (first.sm i) 0 e0 r0)
      (h1 : SMRoundVerify (N := P256Scalar) GT HT p256Coordinates first.noncePoint first.linkedPoint
        (first.sm i) 1 e1 r1) (he : e0 ≠ e1) :
      (∃ alpha₀ alpha₁ : P256Scalar, W + alpha₁ • first.noncePoint = alpha₀ • first.noncePoint) ∨
        ∃ col, ValidTomCollision GT HT col := by
    rcases smExtract_chord p256AffineChordModel h0 h1 he hThree hW hOpen with equation | ⟨p, _, hp⟩
    · exact Or.inl ⟨(r0.alpha : P256Scalar), (r1.alpha : P256Scalar), equation⟩
    · exact Or.inr ⟨⟨p.1, p.2⟩, collisionOfDifferentValues hp⟩
  cases hBit0 : c.smBit i <;> cases hBit1 : c'.smBit i
  · exact (hBit (hBit0.trans hBit1.symm)).elim
  · exact combine (by simpa [hBit0] using ha.smChecks i) (by simpa [hBit1] using hb.smChecks i) hPA'
  · exact combine (by simpa [hBit1] using hb.smChecks i) (by simpa [hBit0] using ha.smChecks i) hPA'.symm
  · exact (hBit (hBit0.trans hBit1.symm)).elim

/-- Under issuance, the same openings of the original BBS commitments give an ECDSA
signature for the actual device message, or the pair exposes a Tom-256 binding collision. -/
theorem parsedDevice_signature_or_collision
    (ha : ParsedDeviceVerify order messageHash Y0 Y1 GT HT cfg stmt first c a)
    (hb : ParsedDeviceVerify order messageHash Y0 Y1 GT HT cfg stmt first c' b)
    (compat : Compatible c c')
    (hiss : IsDeviceEncoding stmt.limbBits
      (((transferFamily compat.2.2.1 a b).map TransferOpenings.blsPair).map fun op => op.1.val)) :
    let ops := (transferFamily compat.2.2.1 a b).map TransferOpenings.blsPair
    (∃ sig, ParsedDeviceSignature order messageHash stmt ops sig) ∨ ∃ col, ValidTomCollision GT HT col := by
  let _ : Module P256Scalar P256Point := p256ScalarModule order
  let os := transferFamily compat.2.2.1 a b
  let ops := os.map TransferOpenings.blsPair
  let ts := os.map TransferOpenings.tomLimb
  let k := first.limbCommitments.length / 2
  let xy := keyXY stmt.limbBits (ops.map fun op => op.1.val)
  let rho := transferFoldedBlindings cfg.bx k ts
  have hK : k = (256 + cfg.bx - 1) / cfg.bx := by
    change (List.ofFn first.tom).length / 2 = _
    rw [List.length_ofFn, ha.viewCount]
    omega
  have hXY : transferFoldedValues cfg.bx k ts = xy := by
    simp only [transferFoldedValues, xy, ts, keyXY, fromLimbs, transferFamily_values_agree,
      hK, ha.bitsFromRequest, ops]
  have hx : (transferFoldedValues cfg.bx k ts).1 < tomOrder := by
    rw [hXY]
    exact hiss.2.2.2.1
  have hy : (transferFoldedValues cfg.bx k ts).2 < tomOrder := by
    rw [hXY]
    exact hiss.2.2.2.2.1
  have hcurve : p256CurveCongruence (transferFoldedValues cfg.bx k ts).1 (transferFoldedValues cfg.bx k ts).2 := by
    rw [hXY]
    exact hiss.2.2.2.2.2
  let Q := p256PointOfCongruence (transferFoldedValues cfg.bx k ts).1 (transferFoldedValues cfg.bx k ts).2 hcurve
  have hOpenTom := transferFamily_tomOpens ha hb compat.2.2.1 hiss
  obtain ⟨hQ, hCoords, hQOpen⟩ := foldTransfer_toCanonicalP256 cfg.bx GT HT hOpenTom hx hy hcurve
  change Q ≠ 0 at hQ
  change p256CanonicalCoordinates Q = some (transferFoldedValues cfg.bx k ts) at hCoords
  change tomCommitPoint GT HT (p256Coordinates Q) rho = foldTom cfg.bx first.limbCommitments at hQOpen
  have hOcc := tomCast_ne_of_lt (fieldChallenge_lt_tomOrder c.onCurve)
    (fieldChallenge_lt_tomOrder c'.onCurve) compat.1
  rcases onCurve_matches_or_collision hOcc ha.onCurveCheck hb.onCurveCheck hQOpen with _ | collision
  · let h := messageHash stmt.message
    let r := p256XModOrder first.noncePoint
    let H := deviceH order h first.noncePoint
    have hH : H ≠ 0 := deviceH_ne_zero ha.messageHashNonzero ha.nonceXNonzero
    have hLink := tomCast_ne_of_lt (fieldChallenge_lt_tomOrder c.link)
      (fieldChallenge_lt_tomOrder c'.link) compat.2.1
    have hThree : (3 : TomScalar) ≠ 0 := by decide
    rcases linkExtract_chord p256AffineChordModel hQ hH hQOpen ha.linkCheck hb.linkCheck hLink hThree with
      ⟨hW, hWOpen⟩ | ⟨p, _, hp⟩
    · rcases smGroup_or_collision ha hb compat.2.2.2 hW hWOpen with ⟨alpha₀, alpha₁, equation⟩ | collision
      · refine Or.inl ⟨(r, (alpha₀ - alpha₁) * r), Q, hQ, hCoords.trans (congrArg some hXY), ?_⟩
        exact recoveredSignatureValid p256XModOrder ha.noncePointFinite hW ha.nonceXNonzero rfl equation
      · exact Or.inr collision
    · exact Or.inr ⟨⟨p.1, p.2⟩, collisionOfDifferentValues hp⟩
  · exact Or.inr collision

end DeviceBinding
