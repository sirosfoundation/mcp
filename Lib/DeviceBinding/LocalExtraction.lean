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

/-- The issued device signature reconstructs the exact announced nonce point. -/
def ParsedDeviceSignatureAt (order : ∀ Q : P256Point, p256Order • Q = 0)
    (messageHash : ByteArray → P256Scalar) (stmt : PublicStatement G1)
    (openings : List (BLSScalar × BLSScalar)) (K : P256Point) (sig : P256Scalar × P256Scalar) : Prop :=
  let _ : Module P256Scalar P256Point := p256ScalarModule order
  let h := messageHash stmt.message
  ∃ Q : P256Point, Q ≠ 0 ∧
    p256CanonicalCoordinates Q = some (keyXY stmt.limbBits (openings.map fun op => op.1.val)) ∧
    SignatureValid p256XModOrder p256Generator Q h sig.1 sig.2 ∧
    (h / sig.2) • p256Generator + (sig.1 / sig.2) • Q = K

private theorem collisionOfDifferentValues {GT HT : Tom} {first second : TomScalar × TomScalar}
    (h : TomBindingCollision GT HT first second) : ValidTomCollision GT HT ⟨first, second⟩ :=
  ⟨fun eq => h.1 (congrArg Prod.fst eq), h.2⟩

private theorem deviceH_ne_zero {order : ∀ Q : P256Point, p256Order • Q = 0}
    {h : P256Scalar} {K : P256Point} (hh : h ≠ 0) (hr : p256XModOrder K ≠ 0) :
    deviceH order h K ≠ 0 := by
  let _ : Module P256Scalar P256Point := p256ScalarModule order
  exact smul_ne_zero (div_ne_zero hh hr) p256Generator_ne_zero

/-- Curve-check failures compare only these three transcript-derived pairs. -/
def onCurveCollisionCandidates (xy rho : TomScalar × TomScalar) (w : OnCurve.Extraction TomScalar) :
    List (BindingCollision TomScalar) :=
  [⟨(w.x, w.rx), (xy.1, rho.1)⟩, ⟨(w.y, w.ry), (xy.2, rho.2)⟩,
    ⟨w.residualOpening, w.zeroOpening⟩]

private theorem onCurve_matches_or_collision {GT HT : Tom} {C : Tom × Tom} {xy rho : TomScalar × TomScalar}
    {first : OnCurve.First Tom} {e e' : TomScalar} {z z' : Fin 8 → TomScalar}
    (he : e ≠ e') (ha : OnCurve.Verify GT HT C.1 C.2 p256B first e z)
    (hb : OnCurve.Verify GT HT C.1 C.2 p256B first e' z')
    (hC : tomCommitPoint GT HT xy rho = C) :
    let w := OnCurve.extract p256B e e' z z'
    ((w.x, w.rx) = (xy.1, rho.1) ∧ (w.y, w.ry) = (xy.2, rho.2) ∧
      w.y ^ 2 = w.x ^ 3 - 3 * w.x + p256B) ∨
      ∃ col ∈ onCurveCollisionCandidates xy rho w, ValidTomCollision GT HT col := by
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
      · exact Or.inr ⟨⟨w.residualOpening, w.zeroOpening⟩, by simp [onCurveCollisionCandidates, w], collision⟩
    · exact Or.inr ⟨⟨(w.y, w.ry), (xy.2, rho.2)⟩, by simp [onCurveCollisionCandidates, w],
        hyEq, hy.trans hy'.symm⟩
  · exact Or.inr ⟨⟨(w.x, w.rx), (xy.1, rho.1)⟩, by simp [onCurveCollisionCandidates, w],
      hxEq, hx.trans hx'.symm⟩

variable {order : ∀ Q : P256Point, p256Order • Q = 0} {messageHash : ByteArray → P256Scalar}
  {Y0 Y1 : G1} {GT HT : Tom} {cfg : TransferConfig} {stmt : PublicStatement G1} {profile : Profile}
  {first : DeviceAnnouncements G1 Tom stmt.commitments.length cfg.reps}
  {c c' : ChallengeWords profile stmt.commitments.length cfg.reps cfg.bc}
  {a b : DeviceResponses stmt.commitments.length cfg.reps}

/-- Use the least SM round with both the required bit and PA differences. -/
def smForkIndex {p : Profile} {l n bits : Nat} {u v : ChallengeWords p l n bits}
    (fork : SMFork u v) : SMRound :=
  Fin.find (fun i => u.smBit i ≠ v.smBit i ∧ paChallenge u i ≠ paChallenge v i) fork

structure SMExtractionData where
  alphaZero : P256Scalar
  alphaOne : P256Scalar
  collisions : List (BindingCollision TomScalar)

def smRoundExtractionData (order : ∀ Q : P256Point, p256Order • Q = 0)
    (K W : P256Point) (rho : TomScalar × TomScalar) (e0 e1 : TomScalar)
    (r0 r1 : SMResponse TomScalar) : SMExtractionData :=
  let _ : Module P256Scalar P256Point := p256ScalarModule order
  let U := (r0.alpha : P256Scalar) • K
  let V := (r1.alpha : P256Scalar) • K
  let w := paExtract e0 e1 r0.pa r1.pa
  let o := paCoordinateOpenings w (smYOpening w (p256Coordinates U) r0)
  let expected := smExpectedOpenings (p256Coordinates W) (p256Coordinates V)
    (p256Coordinates U) rho r1.blindings r0.blindings
  ⟨r0.alpha, r1.alpha, (smCollisionCandidates w o expected).map fun p => ⟨p.1, p.2⟩⟩

/-- Read the bit-zero and bit-one responses from the same selected SM round. -/
def smExtractionData {p : Profile} {l n bits : Nat}
    (order : ∀ Q : P256Point, p256Order • Q = 0) (K W : P256Point) (rho : TomScalar × TomScalar)
    {u v : ChallengeWords p l n bits} (fork : SMFork u v) (a b : DeviceResponses l n) :
    SMExtractionData :=
  let i := smForkIndex fork
  let eu : TomScalar := paChallenge u i
  let ev : TomScalar := paChallenge v i
  if u.smBit i then smRoundExtractionData order K W rho ev eu (b.sm i) (a.sm i)
  else smRoundExtractionData order K W rho eu ev (a.sm i) (b.sm i)

private theorem smGroup_or_collision
    (ha : ParsedDeviceVerify order messageHash Y0 Y1 GT HT cfg stmt first c a)
    (hb : ParsedDeviceVerify order messageHash Y0 Y1 GT HT cfg stmt first c' b)
    (fork : SMFork c c') {W : P256Point} {rho : TomScalar × TomScalar} (hW : W ≠ 0)
    (hOpen : tomCommitPoint GT HT (p256Coordinates W) rho = first.linkedPoint) :
    let _ : Module P256Scalar P256Point := p256ScalarModule order
    let data := smExtractionData order first.noncePoint W rho fork a b
    W + data.alphaOne • first.noncePoint = data.alphaZero • first.noncePoint ∨
      ∃ col ∈ data.collisions, ValidTomCollision GT HT col := by
  let _ : Module P256Scalar P256Point := p256ScalarModule order
  let i := smForkIndex fork
  obtain ⟨hBit, hPA⟩ : c.smBit i ≠ c'.smBit i ∧ paChallenge c i ≠ paChallenge c' i :=
    Fin.find_spec fork
  have hPA' := tomCast_ne_of_lt (paChallenge_lt_tomOrder c i) (paChallenge_lt_tomOrder c' i) hPA
  have hThree : (3 : TomScalar) ≠ 0 := by decide
  have combine {e0 e1 : TomScalar} {r0 r1 : SMResponse TomScalar}
      (h0 : SMRoundVerify (N := P256Scalar) GT HT p256Coordinates first.noncePoint first.linkedPoint
        (first.sm i) 0 e0 r0)
      (h1 : SMRoundVerify (N := P256Scalar) GT HT p256Coordinates first.noncePoint first.linkedPoint
        (first.sm i) 1 e1 r1) (he : e0 ≠ e1) :
      let data := smRoundExtractionData order first.noncePoint W rho e0 e1 r0 r1
      W + data.alphaOne • first.noncePoint = data.alphaZero • first.noncePoint ∨
        ∃ col ∈ data.collisions, ValidTomCollision GT HT col := by
    rcases smExtract_chord p256AffineChordModel h0 h1 he hThree hW hOpen with equation | ⟨p, hpMem, hp⟩
    · exact Or.inl equation
    · exact Or.inr ⟨⟨p.1, p.2⟩, List.mem_map.mpr ⟨p, hpMem, rfl⟩, collisionOfDifferentValues hp⟩
  cases hBit0 : c.smBit i <;> cases hBit1 : c'.smBit i
  · exact (hBit (hBit0.trans hBit1.symm)).elim
  · have h := combine (by simpa [hBit0] using ha.smChecks i) (by simpa [hBit1] using hb.smChecks i) hPA'
    have hBit0' : c.smBit (smForkIndex fork) = false := hBit0
    simpa [smExtractionData, hBit0'] using h
  · have h := combine (by simpa [hBit1] using hb.smChecks i) (by simpa [hBit0] using ha.smChecks i) hPA'.symm
    have hBit0' : c.smBit (smForkIndex fork) = true := hBit0
    simpa [smExtractionData, hBit0'] using h
  · exact (hBit (hBit0.trans hBit1.symm)).elim

/-- The issued limbs are the same integers recovered by the transfers. -/
theorem extractedCoordinates_eq
    (ha : ParsedDeviceVerify order messageHash Y0 Y1 GT HT cfg stmt first c a)
    (forks : TransferForks c c') :
    let os := transferFamily forks a b
    transferFoldedValues cfg.bx (first.limbCommitments.length / 2) (os.map TransferOpenings.tomLimb) =
      keyXY stmt.limbBits ((os.map TransferOpenings.blsPair).map fun op => op.1.val) := by
  have hK : first.limbCommitments.length / 2 = (256 + cfg.bx - 1) / cfg.bx := by
    change (List.ofFn first.tom).length / 2 = _
    rw [List.length_ofFn, ha.viewCount]
    omega
  simp only [transferFoldedValues, keyXY, fromLimbs, transferFamily_values_agree,
    hK, ha.bitsFromRequest]

structure ParsedExtractionData where
  signature : P256Scalar × P256Scalar
  collisions : List (BindingCollision TomScalar)

/-- The explicit output candidates of the curve, link and SM extraction.
The acceptance proof is used only to justify the operations. The
signature candidate and the collision list are functions of the transcript values. -/
def parsedExtractionData
    (ha : ParsedDeviceVerify order messageHash Y0 Y1 GT HT cfg stmt first c a)
    (reply : DeviceResponses stmt.commitments.length cfg.reps) (compat : Compatible c c')
    (hiss : IsDeviceEncoding stmt.limbBits
      (((transferFamily compat.2.2.1 a reply).map TransferOpenings.blsPair).map fun op => op.1.val)) :
    ParsedExtractionData := by
  let os := transferFamily compat.2.2.1 a reply
  let ts := os.map TransferOpenings.tomLimb
  let k := first.limbCommitments.length / 2
  let xy := transferFoldedValues cfg.bx k ts
  let rho := transferFoldedBlindings cfg.bx k ts
  have hcurve : p256CurveCongruence xy.1 xy.2 := by
    rw [show xy = _ from extractedCoordinates_eq (b := reply) ha compat.2.2.1]
    exact hiss.2.2.2.2.2
  let Q := p256PointOfCongruence xy.1 xy.2 hcurve
  let H := deviceH order (messageHash stmt.message) first.noncePoint
  let occ := OnCurve.extract p256B (fieldChallenge c.onCurve : TomScalar)
    (fieldChallenge c'.onCurve : TomScalar) a.onCurve reply.onCurve
  let link := paExtract (fieldChallenge c.link : TomScalar) (fieldChallenge c'.link : TomScalar) a.link reply.link
  let o := paCoordinateOpenings link ((p256Coordinates Q).2, rho.2)
  let expected := linkAnchoredOpenings (p256Coordinates Q) (p256Coordinates H) rho o
  let sm := smExtractionData order first.noncePoint (Q + H) (o.sX.2, o.sY.2) compat.2.2.2 a reply
  let r := p256XModOrder first.noncePoint
  exact ⟨(r, (sm.alphaZero - sm.alphaOne) * r),
    onCurveCollisionCandidates (p256Coordinates Q) rho occ ++
      ((link.u1Left, link.u1Right) :: o.comparisons expected).map (fun p => ⟨p.1, p.2⟩) ++ sm.collisions⟩

/-- Under issuance, the computed signature verifies at the exact announced point,
or the pair exposes a Tom-256 binding collision. -/
theorem parsedExtractionData_point_sound
    (ha : ParsedDeviceVerify order messageHash Y0 Y1 GT HT cfg stmt first c a)
    (hb : ParsedDeviceVerify order messageHash Y0 Y1 GT HT cfg stmt first c' b)
    (compat : Compatible c c')
    (hiss : IsDeviceEncoding stmt.limbBits
      (((transferFamily compat.2.2.1 a b).map TransferOpenings.blsPair).map fun op => op.1.val)) :
    let ops := (transferFamily compat.2.2.1 a b).map TransferOpenings.blsPair
    let data := parsedExtractionData ha b compat hiss
    ParsedDeviceSignatureAt order messageHash stmt ops first.noncePoint data.signature ∨
      ∃ col ∈ data.collisions, ValidTomCollision GT HT col := by
  let _ : Module P256Scalar P256Point := p256ScalarModule order
  let os := transferFamily compat.2.2.1 a b
  let ops := os.map TransferOpenings.blsPair
  let ts := os.map TransferOpenings.tomLimb
  let k := first.limbCommitments.length / 2
  let xy := keyXY stmt.limbBits (ops.map fun op => op.1.val)
  let rho := transferFoldedBlindings cfg.bx k ts
  have hXY : transferFoldedValues cfg.bx k ts = xy :=
    extractedCoordinates_eq (b := b) ha compat.2.2.1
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
  let data := parsedExtractionData ha b compat hiss
  rcases onCurve_matches_or_collision hOcc ha.onCurveCheck hb.onCurveCheck hQOpen with _ | ⟨col, hmem, hcol⟩
  · let h := messageHash stmt.message
    let H := deviceH order h first.noncePoint
    have hH : H ≠ 0 := deviceH_ne_zero ha.messageHashNonzero ha.nonceXNonzero
    have hLink := tomCast_ne_of_lt (fieldChallenge_lt_tomOrder c.link)
      (fieldChallenge_lt_tomOrder c'.link) compat.2.1
    have hThree : (3 : TomScalar) ≠ 0 := by decide
    rcases linkExtract_chord p256AffineChordModel hQ hH hQOpen ha.linkCheck hb.linkCheck hLink hThree with
      ⟨hW, hWOpen⟩ | ⟨p, hmem, hp⟩
    · rcases smGroup_or_collision ha hb compat.2.2.2 hW hWOpen with equation | ⟨col, hmem, hcol⟩
      · exact Or.inl ⟨Q, hQ, hCoords.trans (congrArg some hXY),
          recoveredSignatureValid p256XModOrder ha.noncePointFinite hW ha.nonceXNonzero rfl equation,
          recoveredSignaturePoint p256XModOrder hW ha.nonceXNonzero rfl equation⟩
      · exact Or.inr ⟨col, List.mem_append_right _ hmem, hcol⟩
    · exact Or.inr ⟨⟨p.1, p.2⟩,
        List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hmem, rfl⟩)),
        collisionOfDifferentValues hp⟩
  · exact Or.inr ⟨col, List.mem_append_left _ (List.mem_append_left _ hmem), hcol⟩

/-- Under issuance, the same openings of the original BBS commitments give an ECDSA
signature for the actual device message, or the pair exposes a Tom-256 binding collision. -/
theorem parsedExtractionData_sound
    (ha : ParsedDeviceVerify order messageHash Y0 Y1 GT HT cfg stmt first c a)
    (hb : ParsedDeviceVerify order messageHash Y0 Y1 GT HT cfg stmt first c' b)
    (compat : Compatible c c')
    (hiss : IsDeviceEncoding stmt.limbBits
      (((transferFamily compat.2.2.1 a b).map TransferOpenings.blsPair).map fun op => op.1.val)) :
    let ops := (transferFamily compat.2.2.1 a b).map TransferOpenings.blsPair
    let data := parsedExtractionData ha b compat hiss
    ParsedDeviceSignature order messageHash stmt ops data.signature ∨
      ∃ col ∈ data.collisions, ValidTomCollision GT HT col := by
  rcases parsedExtractionData_point_sound ha hb compat hiss with ⟨Q, hQ, hcoords, hsig, _⟩ | collision
  · exact Or.inl ⟨Q, hQ, hcoords, hsig⟩
  · exact Or.inr collision

/-- A compatible pair produces a message-bound signature or an explicit collision. -/
theorem parsedDevice_signature_or_collision
    (ha : ParsedDeviceVerify order messageHash Y0 Y1 GT HT cfg stmt first c a)
    (hb : ParsedDeviceVerify order messageHash Y0 Y1 GT HT cfg stmt first c' b)
    (compat : Compatible c c')
    (hiss : IsDeviceEncoding stmt.limbBits
      (((transferFamily compat.2.2.1 a b).map TransferOpenings.blsPair).map fun op => op.1.val)) :
    let ops := (transferFamily compat.2.2.1 a b).map TransferOpenings.blsPair
    (∃ sig, ParsedDeviceSignature order messageHash stmt ops sig) ∨ ∃ col, ValidTomCollision GT HT col := by
  rcases parsedExtractionData_sound ha hb compat hiss with h | ⟨col, _, hcol⟩
  · exact Or.inl ⟨_, h⟩
  · exact Or.inr ⟨col, hcol⟩

end DeviceBinding
