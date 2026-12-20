-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
module

public import DeviceBinding.PointAddition
import Mathlib.Tactic.Abel

/-! # Scalar-multiplication round extraction (A.7.2.7.4)

A pair for opposite bits reveals openings of both round points. Distinct PA challenges
give a chord and an opening of the round's commitment to W, or a Pedersen binding
collision. An independently established finite P-256 point W anchors the chord on the
curve. The resulting group equation gives the difference of the revealed multipliers.
-/

@[expose] public section

namespace DeviceBinding

/-- The P-256 group order `n` from A.7.2.2. -/
def p256Order : ℕ := 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551

variable {F N Tom P : Type*} [Field F] [Field N] [AddCommGroup Tom] [Module F Tom]
  [AddCommGroup P] [Module N P]

/-- The affine point law needed to interpret PAVerify's coordinate relations. -/
structure AffineChordModel (F P : Type*) [Field F] [AddCommGroup P] where
  coordinates : P → F × F
  finite_injective : ∀ {A B}, A ≠ 0 → B ≠ 0 → coordinates A = coordinates B → A = B
  addition : ∀ {A B}, A ≠ 0 → B ≠ 0 → (coordinates A).1 ≠ (coordinates B).1 →
    A + B ≠ 0 ∧ PAChord (coordinates A) (coordinates B) (coordinates (A + B))

theorem AffineChordModel.chord_eq (model : AffineChordModel F P) {A B S : P}
    (hA : A ≠ 0) (hB : B ≠ 0) (hS : S ≠ 0)
    (h : PAChord (model.coordinates A) (model.coordinates B) (model.coordinates S)) :
    A + B = S := by
  obtain ⟨hSum, hChord⟩ := model.addition hA hB h.xDistinct
  exact model.finite_injective hSum hS (hChord.sum_unique h)

def tomCommitPoint (GT HT : Tom) (coordinates blindings : F × F) : Tom × Tom :=
  (tomCommit GT HT (coordinates.1, blindings.1), tomCommit GT HT (coordinates.2, blindings.2))

structure SMFirst (Tom : Type*) where
  C_U : Tom × Tom
  C_V : Tom × Tom
  pa : PAAnnouncement Tom

def SMFirst.selected (first : SMFirst Tom) (bit : ℕ) : Tom × Tom :=
  if bit = 0 then first.C_U else first.C_V

def SMFirst.paCommitments (first : SMFirst Tom) (C_W : Tom × Tom) : PACommitments Tom :=
  ⟨C_W.1, C_W.2, first.C_V.1, first.C_V.2, first.C_U.1, first.C_U.2⟩

structure SMResponse (F : Type*) where
  alpha : ℕ
  blindings : F × F
  pa : PAResponse F

/-- `SMRoundVerify` on its parsed domain, with `alpha` as a nonnegative integer. -/
structure SMRoundVerify (GT HT : Tom) (coordinates : P → F × F) (K : P) (C_W : Tom × Tom)
    (first : SMFirst Tom) (bit : ℕ) (e : F) (res : SMResponse F) : Prop where
  alphaNonzero : res.alpha ≠ 0
  alphaCanonical : res.alpha < p256Order
  bitValid : bit = 0 ∨ bit = 1
  pointNonidentity : (res.alpha : N) • K ≠ 0
  openingCheck : tomCommitPoint GT HT (coordinates ((res.alpha : N) • K)) res.blindings =
    first.selected bit
  paCheck : PAVerify GT HT (first.paCommitments C_W) first.pa e res.pa

theorem SMRoundVerify.base_nonidentity {GT HT : Tom} {coordinates : P → F × F}
    {K : P} {C_W : Tom × Tom} {first : SMFirst Tom} {bit : ℕ} {e : F} {res : SMResponse F}
    (h : SMRoundVerify (N := N) GT HT coordinates K C_W first bit e res) : K ≠ 0 := by
  intro hK
  exact h.pointNonidentity (by rw [hK, smul_zero])

/-- The opening of `C_W[1]` is the extracted opening of P3 minus the bit-0 opening of `C_U[1]`. -/
def smYOpening (w : PAResponse F) (U : F × F) (rU : SMResponse F) : F × F :=
  w.p3Opening - (U.2, rU.blindings.2)

theorem smExtract_yOpening {GT HT : Tom} {coordinates : P → F × F} {K : P}
    {C_W : Tom × Tom} {first : SMFirst Tom} {e0 e1 : F} {r0 r1 : SMResponse F}
    (h0 : SMRoundVerify (N := N) GT HT coordinates K C_W first 0 e0 r0)
    (h1 : SMRoundVerify (N := N) GT HT coordinates K C_W first 1 e1 r1)
    (he : e0 ≠ e1) :
    C_W.2 = tomCommit GT HT (smYOpening (paExtract e0 e1 r0.pa r1.pa)
      (coordinates ((r0.alpha : N) • K)) r0) := by
  have h := paExtract_equations he h0.paCheck h1.paCheck
  have hU := congrArg Prod.snd h0.openingCheck
  change tomCommit GT HT ((coordinates ((r0.alpha : N) • K)).2, r0.blindings.2) = first.C_U.2 at hU
  rw [smYOpening, map_sub, hU, ← h.openP3]
  change C_W.2 = C_W.2 + first.C_U.2 - first.C_U.2
  abel

/-- Two accepting responses recover all W, V and U coordinate openings and a chord,
or the two extracted openings of U1 reveal a binding collision. -/
theorem smExtract_pa {GT HT : Tom} {coordinates : P → F × F} {K : P}
    {C_W : Tom × Tom} {first : SMFirst Tom} {e0 e1 : F} {r0 r1 : SMResponse F}
    (h0 : SMRoundVerify (N := N) GT HT coordinates K C_W first 0 e0 r0)
    (h1 : SMRoundVerify (N := N) GT HT coordinates K C_W first 1 e1 r1)
    (he : e0 ≠ e1) (h3 : (3 : F) ≠ 0) :
    let w := paExtract e0 e1 r0.pa r1.pa
    let o := paCoordinateOpenings w (smYOpening w (coordinates ((r0.alpha : N) • K)) r0)
    PAOpens GT HT (first.paCommitments C_W) o ∧ PAChord o.pointA o.pointB o.pointS ∨
      TomBindingCollision GT HT w.u1Left w.u1Right :=
  paExtract_chord he h0.paCheck h1.paCheck h3 (smExtract_yOpening h0 h1 he)

/-- Independent openings of the W, V and U coordinate commitments. -/
def smExpectedOpenings (W V U rW rV rU : F × F) : PAOpenings F :=
  ⟨(W.1, rW.1), (W.2, rW.2), (V.1, rV.1), (V.2, rV.2), (U.1, rU.1), (U.2, rU.2)⟩

def smCollisionCandidates (w : PAResponse F) (o expected : PAOpenings F) :
    List ((F × F) × (F × F)) :=
  (w.u1Left, w.u1Right) :: o.comparisons expected

/-- Opposite-bit round responses and the independent P-256 opening of W give
`W + alpha₁ • K = alpha₀ • K`. Every binding-failure candidate is a pair computed
from the responses and that opening, from a list of seven pairs. In the shared-bit
profile the same two responses have `e0 = 0` and `e1 = 1`, so `zero_ne_one` gives
the required difference of PA challenges. -/
theorem smExtract_chord {GT HT : Tom} {K W : P} {C_W : Tom × Tom} {first : SMFirst Tom}
    {e0 e1 : F} {r0 r1 : SMResponse F} {rW : F × F} (model : AffineChordModel F P)
    (h0 : SMRoundVerify (N := N) GT HT model.coordinates K C_W first 0 e0 r0)
    (h1 : SMRoundVerify (N := N) GT HT model.coordinates K C_W first 1 e1 r1)
    (he : e0 ≠ e1) (h3 : (3 : F) ≠ 0) (hW : W ≠ 0)
    (hOpenW : tomCommitPoint GT HT (model.coordinates W) rW = C_W) :
    let U := (r0.alpha : N) • K
    let V := (r1.alpha : N) • K
    let w := paExtract e0 e1 r0.pa r1.pa
    let o := paCoordinateOpenings w (smYOpening w (model.coordinates U) r0)
    let expected := smExpectedOpenings (model.coordinates W) (model.coordinates V)
      (model.coordinates U) rW r1.blindings r0.blindings
    W + V = U ∨ ∃ pair ∈ smCollisionCandidates w o expected, TomBindingCollision GT HT pair.1 pair.2 := by
  let U := (r0.alpha : N) • K
  let V := (r1.alpha : N) • K
  let w := paExtract e0 e1 r0.pa r1.pa
  let o := paCoordinateOpenings w (smYOpening w (model.coordinates U) r0)
  let expected := smExpectedOpenings (model.coordinates W) (model.coordinates V)
    (model.coordinates U) rW r1.blindings r0.blindings
  change W + V = U ∨ ∃ pair ∈ smCollisionCandidates w o expected, TomBindingCollision GT HT pair.1 pair.2
  rcases smExtract_pa h0 h1 he h3 with ⟨hOpens, hChord⟩ | collision
  · have hU : tomCommitPoint GT HT (model.coordinates U) r0.blindings = first.C_U := by
      simpa [SMFirst.selected] using h0.openingCheck
    have hV : tomCommitPoint GT HT (model.coordinates V) r1.blindings = first.C_V := by
      simpa [SMFirst.selected] using h1.openingCheck
    have hExpected : PAOpens GT HT (first.paCommitments C_W) expected := by
      exact ⟨congrArg Prod.fst hOpenW.symm, congrArg Prod.snd hOpenW.symm,
        congrArg Prod.fst hV.symm, congrArg Prod.snd hV.symm,
        congrArg Prod.fst hU.symm, congrArg Prod.snd hU.symm⟩
    rcases paAlign_chord hOpens hExpected hChord with hh | ⟨pair, hp, hc⟩
    · exact Or.inl (model.chord_eq hW h1.pointNonidentity h0.pointNonidentity hh)
    · exact Or.inr ⟨pair, List.mem_cons_of_mem _ hp, hc⟩
  · exact Or.inr ⟨(w.u1Left, w.u1Right), List.mem_cons_self, collision⟩

end DeviceBinding
