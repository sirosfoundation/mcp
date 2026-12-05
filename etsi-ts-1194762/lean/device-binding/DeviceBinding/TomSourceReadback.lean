-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.TomSourceArithmetic

namespace DeviceBinding.AcceptedTranscript.TomSource

/-- On the ACL2 source domain, admission of an affine word is witnessed by
the canonical coordinate ranges and the integer curve congruence. -/
def admitted : Option (Nat × Nat) → Prop
  | none => True
  | some (x, y) => x < tomBasePrime ∧ y < tomBasePrime ∧
    ((y : Int)^2) % (tomBasePrime : Int) =
      ((x : Int)^3 - 3*x + (tomBInteger : Int)) % (tomBasePrime : Int)

def frame : Option (Nat × Nat) → ByteArray
  | none => bytes (List.replicate 33 0)
  | some (x, y) => frameSec1Finite x y

theorem point_of_admitted (word : Option (Nat × Nat)) (ok : admitted word) :
    word ∈ Set.range tomCanonicalCoordinates := by
  cases word with
  | none => exact ⟨0, rfl⟩
  | some xy =>
    obtain ⟨x, y⟩ := xy
    obtain ⟨hx, hy, eqn⟩ := ok
    have eqn' := sec1Equation_of_residue eqn
    have nonsingular : tomCurve.Nonsingular (x : TomCoordinate) (y : TomCoordinate) := by
      apply (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero (by decide : tomCurve.Δ ≠ 0)).mp
      apply (tomCurve.equation_iff _ _).mpr
      change _ ^ 2 + 0 * _ * _ + 0 * _ = _ ^ 3 + 0 * _ ^ 2 + (-3) * _ + (tomBInteger : TomCoordinate)
      simpa only [zero_mul, add_zero, neg_mul, sub_eq_add_neg] using eqn'
    exact ⟨.some x y nonsingular, by
      simp only [tomCanonicalCoordinates, ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy]⟩

/-- Every successful source decode, including the reserved identity, is
read by the native verifier at precisely the original wire word. The
premises are the conclusions of ACL2's ep-tom-source-decode-reframe. -/
theorem nativeRead_of_sourceWord {input : ByteArray} {word : Option (Nat × Nat)}
    (ok : admitted word) (same : frame word = input) :
    ∃ src : Point, src.val = word ∧ readTomCompressed input = some (interpretation.point src) := by
  let src : Point := ⟨word, point_of_admitted word ok⟩
  refine ⟨src, rfl, ?_⟩
  have framed : encode src = frame word := by
    cases word <;> rfl
  rw [← same, ← framed, encode_correct, readTomCompressed_encode]

end DeviceBinding.AcceptedTranscript.TomSource
