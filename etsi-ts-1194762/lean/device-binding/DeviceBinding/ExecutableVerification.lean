-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ParsedVerifier

/-! # Executable checks for parsed device proofs

These decisions inspect finite index ranges and compare the same values as
`ParsedDeviceVerify`. The verifier takes the group operations, equality tests,
Pedersen generators and message hash at the typed profile boundary.
-/

namespace DeviceBinding

local instance {n : Nat} {p : Fin n → Prop} [DecidablePred p] : Decidable (∀ i, p i) :=
  decidable_of_iff (∀ i ∈ List.finRange n, p i)
    ⟨fun h i => h i (List.mem_finRange i), fun h i _ => h i⟩

local instance {n : Nat} {p : Fin n → Prop} [DecidablePred p] : Decidable (∃ i, p i) :=
  decidable_of_iff (∃ i ∈ List.finRange n, p i)
    ⟨fun ⟨i, _, hi⟩ => ⟨i, hi⟩, fun ⟨i, hi⟩ => ⟨i, List.mem_finRange i, hi⟩⟩

local instance {n : Nat} {A : Type} [DecidableEq A] : DecidableEq (Fin n → A) :=
  fun f g => decidable_of_iff (∀ i, f i = g i) ⟨funext, congrFun⟩

/-- P-256 equality inspects the point at infinity or the two affine coordinates. -/
def p256PointDecidableEq : DecidableEq P256Point := fun a b => by
  cases a <;> cases b
  · exact isTrue rfl
  · exact isFalse (by intro h; cases h)
  · exact isFalse (by intro h; cases h)
  · rw [WeierstrassCurve.Affine.Point.some.injEq]
    infer_instance

local instance : DecidableEq P256Point := p256PointDecidableEq

private def transferConfigDecision (cfg : TransferConfig) : Decidable cfg.Valid := by
  apply decidable_of_iff
    (1 ≤ cfg.reps ∧ cfg.reps ≤ 4 ∧ cfg.bc % 8 = 0 ∧ 64 ≤ cfg.bc ∧ cfg.bc ≤ 128 ∧
      8 ≤ cfg.bf ∧ cfg.bf ≤ 32 ∧ cfg.bx + cfg.bc + cfg.bf ≤ 254 ∧ 128 ≤ cfg.reps * cfg.bc)
  constructor <;> (rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩; exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩)

variable {G1 Tom : Type} [AddCommGroup G1] [Module BLSScalar G1] [DecidableEq G1]
  [AddCommGroup Tom] [Module TomScalar Tom] [DecidableEq Tom]

private def transferVerifyDecision (cfg : TransferConfig) (Y0 Y1 : G1) (GT HT : Tom)
    (stm : TransferStatement G1 Tom) (response : TransferResponse) :
    Decidable (TransferVerify cfg Y0 Y1 GT HT stm response) := by
  apply decidable_of_iff
    (cfg.lower ≤ response.z ∧ response.z < cfg.upper ∧ response.c < cfg.challengeBound ∧
      (response.z : BLSScalar) • Y0 + response.s1 • Y1 = stm.K1 + (response.c : BLSScalar) • stm.D ∧
      (response.z : TomScalar) • GT + response.s2 • HT = stm.K2 + (response.c : TomScalar) • stm.T)
  constructor <;> (rintro ⟨h₁, h₂, h₃, h₄, h₅⟩; exact ⟨h₁, h₂, h₃, h₄, h₅⟩)

private def paVerifyDecision (GT HT : Tom) (C : PACommitments Tom) (ann : PAAnnouncement Tom)
    (e : TomScalar) (z : PAResponse TomScalar) : Decidable (PAVerify GT HT C ann e z) := by
  apply decidable_of_iff
    (ann.U1 ≠ 0 ∧
      tomCommit GT HT (z.t, z.rt) = ann.T1 + e • ann.Ct ∧
      tomCommit GT HT (z.f, z.rf) = ann.T2 + e • C.f1 ∧
      z.t • C.f1 + z.e1 • HT = ann.T3 + e • C.p1 ∧
      z.t • ann.Ct + z.e2 • HT = ann.T4 + e • C.p2 ∧
      tomCommit GT HT (z.g, z.rg) = ann.T5 + e • C.f3 ∧
      z.g • ann.Ct + z.e3 • HT = ann.T6 + e • C.p3 ∧
      z.v3 • GT = ann.U3 + e • ann.U1 ∧
      z.v1 • C.f1 + z.v2 • HT = ann.U2 + e • ann.U1)
  constructor <;> (rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩; exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩)

private def onCurveVerifyDecision (G H Cx Cy : Tom) (b : TomScalar) (f : OnCurve.First Tom)
    (e : TomScalar) (z : Fin 8 → TomScalar) : Decidable (OnCurve.Verify G H Cx Cy b f e z) := by
  apply decidable_of_iff
    (OnCurve.commit G H (z 0) (z 1) = f.ann 0 + e • Cx ∧
      OnCurve.commit G H (z 2) (z 3) = f.ann 1 + e • Cy ∧
      OnCurve.commit Cx H (z 0) (z 4) = f.ann 2 + e • f.xSq ∧
      OnCurve.commit f.xSq H (z 0) (z 5) = f.ann 3 + e • f.xCube ∧
      OnCurve.commit Cy H (z 2) (z 6) = f.ann 4 + e • f.ySq ∧
      z 7 • H = f.ann 5 + e • OnCurve.residual G Cx f b)
  constructor <;> (rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩; exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩)

private def smRoundVerifyDecision (order : ∀ Q : P256Point, p256Order • Q = 0)
    (GT HT : Tom) (K : P256Point) (C_W : Tom × Tom) (first : SMFirst Tom) (bit : Nat)
    (e : TomScalar) (res : SMResponse TomScalar) :
    Decidable (let _ : Module P256Scalar P256Point := p256ScalarModule order
      SMRoundVerify (N := P256Scalar) GT HT p256Coordinates K C_W first bit e res) := by
  let _ : Module P256Scalar P256Point := p256ScalarModule order
  let U := (res.alpha : P256Scalar) • K
  letI := paVerifyDecision GT HT (first.paCommitments C_W) first.pa e res.pa
  apply decidable_of_iff
    (res.alpha ≠ 0 ∧ res.alpha < p256Order ∧ (bit = 0 ∨ bit = 1) ∧ U ≠ 0 ∧
      tomCommitPoint GT HT (p256Coordinates U) res.blindings = first.selected bit ∧
      PAVerify GT HT (first.paCommitments C_W) first.pa e res.pa)
  constructor <;> (rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩; exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩)

/-- All configuration, point, group, and finite indexed checks of the non-batched verifier. -/
def parsedDeviceVerifyDecision (order : ∀ Q : P256Point, p256Order • Q = 0)
    (messageHash : ByteArray → P256Scalar) (Y0 Y1 : G1) (GT HT : Tom) (cfg : TransferConfig)
    (stmt : PublicStatement G1) {profile : Profile}
    (first : DeviceAnnouncements G1 Tom stmt.commitments.length cfg.reps)
    (words : ChallengeWords profile stmt.commitments.length cfg.reps cfg.bc)
    (reply : DeviceResponses stmt.commitments.length cfg.reps) :
    Decidable (ParsedDeviceVerify order messageHash Y0 Y1 GT HT cfg stmt first words reply) := by
  let _ : Module P256Scalar P256Point := p256ScalarModule order
  let folded := foldTom cfg.bx first.limbCommitments
  let h := messageHash stmt.message
  let K := first.noncePoint
  let C := linkCommitments folded
    (tomCommitPoint GT HT (p256Coordinates (deviceH order h K)) (0, 0)) first.linkedPoint
  let link := PAVerify GT HT C first.link (fieldChallenge words.link : TomScalar) reply.link
  let transfer := fun (j : Fin stmt.commitments.length) (i : Fin cfg.reps) =>
    TransferVerify cfg Y0 Y1 GT HT (first.transferStatement (stmt.commitments.get j) j i)
      ((reply.transfer j i).response (words.transfer j i).val)
  let onCurve := OnCurve.Verify GT HT folded.1 folded.2 p256B first.onCurve
    (fieldChallenge words.onCurve : TomScalar) reply.onCurve
  let sm := fun i : SMRound => SMRoundVerify (N := P256Scalar) GT HT p256Coordinates K first.linkedPoint
    (first.sm i) (words.smBit i).toNat (paChallenge words i : TomScalar) (reply.sm i)
  letI := transferConfigDecision cfg
  letI : Decidable link := paVerifyDecision GT HT C first.link _ _
  letI : ∀ j i, Decidable (transfer j i) := fun j i => transferVerifyDecision cfg Y0 Y1 GT HT _ _
  letI : Decidable onCurve := onCurveVerifyDecision GT HT folded.1 folded.2 p256B first.onCurve _ _
  letI : DecidablePred sm := fun i => smRoundVerifyDecision order GT HT K first.linkedPoint (first.sm i) _ _ _
  apply decidable_of_iff
    (cfg.bx = stmt.limbBits ∧ (cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) ∧ cfg.Valid ∧
      stmt.commitments.length = 2 * ((256 + cfg.bx - 1) / cfg.bx) ∧ K ≠ 0 ∧ h ≠ 0 ∧ p256XModOrder K ≠ 0 ∧
      link ∧ (∀ j i, transfer j i) ∧ onCurve ∧ (∀ i, sm i))
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩
  all_goals exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩

/-- A finite scan uses one set of indices for both the bit and arithmetic challenge tests. -/
def compatibleDecision {p : Profile} {limbs reps bits : Nat}
    (c c' : ChallengeWords p limbs reps bits) : Decidable (Compatible c c') := by
  unfold Compatible TransferForks SMFork
  infer_instance

private local instance (p : Profile) : DecidableEq (PAWords p) := by
  cases p
  · change DecidableEq Unit
    infer_instance
  · change DecidableEq (SMRound → FieldWord)
    infer_instance

deriving instance DecidableEq for ChallengeWords

deriving instance DecidableEq for PAAnnouncement, SMFirst, OnCurve.First, DeviceAnnouncements

end DeviceBinding
