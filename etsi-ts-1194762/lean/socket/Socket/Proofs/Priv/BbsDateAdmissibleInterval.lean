-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.BbsDateProfileUnlink
import Mathlib.Data.Nat.Size

/-! # Packed date intervals and admissible BBS/date credentials

The input contains the packed bounds of a decoded DATE attribute with one
scalar. This is the numeric part of Annex A.7.3.7.3–5. The weights and digits
use the formulas of A.7.3.2, as in ACL2's rp-range-bases and rp-range-digits.
-/

namespace Socket.BbsDate.Profile

open scoped BigOperators

/-- Public request inputs after decoding the DATE attribute and date parameters. -/
structure PackedDateRequest where
  bits : ℕ
  ge : Option ℕ
  le : Option ℕ

namespace PackedDateRequest

/-- The lower bound is zero when the public request has no lower cutoff. -/
def lo (req : PackedDateRequest) : ℕ := req.ge.getD 0

/-- An absent upper cutoff uses the attribute maximum. A present upper cutoff
is clipped at that maximum. -/
def hi (req : PackedDateRequest) : ℕ :=
  min (req.le.getD (2 ^ req.bits - 1)) (2 ^ req.bits - 1)

def width (req : PackedDateRequest) : ℕ := req.hi - req.lo

/-- The numeric part of the public verifier's request check. -/
def Accepted (req : PackedDateRequest) : Prop :=
  16 ≤ req.bits ∧ req.bits ≤ 32 ∧ req.lo < req.hi

/-- The prover applies its public inclusive window policy after request setup. -/
def WindowAccepted (req : PackedDateRequest) (minWindow : ℕ) : Prop :=
  req.Accepted ∧ minWindow ≤ req.width + 1

/-- After attribute and parameter decoding, DateRangeCheckRequest succeeds
exactly when this numeric setup returns the selected interval. -/
def setup (req : PackedDateRequest) : Option (ℕ × ℕ) :=
  if 16 ≤ req.bits ∧ req.bits ≤ 32 ∧ req.lo < req.hi then some (req.lo, req.hi) else none

theorem setup_eq_some_iff (req : PackedDateRequest) (lo hi : ℕ) :
    req.setup = some (lo, hi) ↔ req.Accepted ∧ req.lo = lo ∧ req.hi = hi := by
  by_cases h : 16 ≤ req.bits ∧ req.bits ≤ 32 ∧ req.lo < req.hi
  · simp [setup, Accepted, h]
  · simp [setup, Accepted, h]

/-- DateRangeProve additionally checks the public inclusive window length. -/
def checkWindow (req : PackedDateRequest) (minWindow : ℕ) : Bool :=
  req.setup.isSome && decide (minWindow ≤ req.width + 1)

theorem checkWindow_eq_true_iff (req : PackedDateRequest) (minWindow : ℕ) :
    req.checkWindow minWindow = true ↔ req.WindowAccepted minWindow := by
  by_cases h : 16 ≤ req.bits ∧ req.bits ≤ 32 ∧ req.lo < req.hi
  · simp [checkWindow, setup, WindowAccepted, Accepted, h]
  · simp [checkWindow, setup, WindowAccepted, Accepted, h]

theorem width_pos {req : PackedDateRequest} (h : req.Accepted) : 0 < req.width :=
  Nat.sub_pos_of_lt h.2.2

theorem hi_lt_profile_limit {req : PackedDateRequest} (h : req.Accepted) : req.hi < 2 ^ 32 := by
  have hp : 0 < 2 ^ req.bits := by positivity
  exact ((min_le_right _ _).trans_lt (Nat.sub_lt hp (by decide))).trans_le
    (Nat.pow_le_pow_right (by decide) h.2.1)

theorem width_lt_profile_limit {req : PackedDateRequest} (h : req.Accepted) : req.width < 2 ^ 32 :=
  (Nat.sub_le _ _).trans_lt (hi_lt_profile_limit h)

/-- The integer displacement supplied as v to range_proof_gen. -/
def offset (req : PackedDateRequest) (m : ℤ) : ℕ := (m - (req.lo : ℤ)).toNat

theorem offset_le_width {req : PackedDateRequest} {m : ℤ}
    (h : req.Accepted) (hhi : m ≤ (req.hi : ℤ)) : req.offset m ≤ req.width := by
  rw [offset, Int.toNat_le, width, Int.ofNat_sub h.2.2.le]
  omega

end PackedDateRequest

/-- Index of the last digit, so the positive width has Nat.size width digits. -/
def intervalLast (width : ℕ) : ℕ := Nat.size width - 1

theorem intervalDigitCount (width : ℕ) (hw : 0 < width) :
    intervalLast width + 1 = Nat.size width := by
  have hn := Nat.size_pos.mpr hw
  unfold intervalLast
  omega

private theorem cutoff_le_width {width : ℕ} (h : 0 < width) :
    2 ^ intervalLast width ≤ width := by
  apply Nat.lt_size.mp
  have hn := Nat.size_pos.mpr h
  unfold intervalLast
  omega

private theorem width_lt_twice_cutoff (width : ℕ) : width < 2 ^ intervalLast width * 2 := by
  rw [← pow_succ]
  apply Nat.size_le.mp
  unfold intervalLast
  omega

/-- Last weight of range_bases. The preceding weights are powers of two. -/
def intervalLastWeight (width : ℕ) : ℕ := width - 2 ^ intervalLast width + 1

def intervalWeights (width : ℕ) : DateRange.Digits (intervalLast width) ℕ :=
  Fin.snoc (fun i => 2 ^ i.val) (intervalLastWeight width)

theorem intervalWeight_castSucc (width : ℕ) (i : Fin (intervalLast width)) :
    intervalWeights width i.castSucc = 2 ^ i.val := by simp [intervalWeights]

theorem intervalWeight_last (width : ℕ) :
    intervalWeights width (Fin.last (intervalLast width)) = intervalLastWeight width := by
  simp [intervalWeights]

/-- The indexed socket bases have the same list form as range_bases. -/
theorem intervalWeights_toList (width : ℕ) :
    List.ofFn (intervalWeights width) =
      (List.range (intervalLast width)).map (fun i => 2 ^ i) ++ [intervalLastWeight width] := by
  rw [List.ofFn_succ']
  simp only [intervalWeight_castSucc, intervalWeight_last, List.concat_eq_append]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp

theorem intervalLastWeight_pos (width : ℕ) : 0 < intervalLastWeight width :=
  Nat.zero_lt_succ _

theorem intervalLastWeight_le_width {width : ℕ} (h : 0 < width) :
    intervalLastWeight width ≤ width := by
  have hcut := cutoff_le_width h
  have hp : 0 < 2 ^ intervalLast width := by positivity
  unfold intervalLastWeight
  omega

/-- Value left for the binary digits after the final weight is selected. -/
def intervalRemaining (width v : ℕ) : ℕ :=
  if 2 ^ intervalLast width ≤ v then v - intervalLastWeight width else v

/-- Digits of range_digits. The last bit selects the public final weight.
The lower bits are the divide-and-reduce digits of the remaining integer. -/
def intervalDigits (width v : ℕ) : DateRange.Digits (intervalLast width) Bool :=
  Fin.snoc (fun i => (intervalRemaining width v).testBit i.val) (decide (2 ^ intervalLast width ≤ v))

theorem intervalDigit_castSucc (width v : ℕ) (i : Fin (intervalLast width)) :
    intervalDigits width v i.castSucc = decide (intervalRemaining width v / 2 ^ i.val % 2 = 1) := by
  rw [intervalDigits, Fin.snoc_castSucc, Nat.testBit_eq_decide_div_mod_eq]

theorem intervalDigit_last (width v : ℕ) :
    intervalDigits width v (Fin.last (intervalLast width)) = decide (2 ^ intervalLast width ≤ v) := by
  simp [intervalDigits]

/-- The numeric digit list uses the same division and remainder as range_digits. -/
theorem intervalDigits_toList (width v : ℕ) :
    List.ofFn (fun i => if intervalDigits width v i then 1 else 0 : DateRange.Digits (intervalLast width) ℕ) =
      (List.range (intervalLast width)).map (fun i => intervalRemaining width v / 2 ^ i % 2) ++
        [if 2 ^ intervalLast width ≤ v then 1 else 0] := by
  rw [List.ofFn_succ']
  simp only [intervalDigit_castSucc, intervalDigit_last, decide_eq_true_eq, List.concat_eq_append]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
    have hmod := Nat.mod_lt (intervalRemaining width v / 2 ^ i) (by decide : 0 < 2)
    split <;> omega

private theorem binaryValue (n v : ℕ) (h : v < 2 ^ n) :
    (∑ i : Fin n, 2 ^ i.val * (if v.testBit i.val then 1 else 0)) = v := by
  induction n generalizing v with
  | zero =>
    have hv : v = 0 := by simpa using h
    simp [hv]
  | succ n ih =>
    have hq : v / 2 < 2 ^ n := (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [pow_succ] using h)
    have hshift (i : ℕ) : v.testBit (i + 1) = (v / 2).testBit i := by
      have hs := Nat.testBit_shiftRight (i := 1) (j := i) v
      rw [Nat.shiftRight_eq_div_pow, pow_one, Nat.add_comm] at hs
      exact hs.symm
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, hshift, pow_succ', mul_assoc]
    rw [← Finset.mul_sum, ih (v / 2) hq]
    change (if v.testBit 0 then 1 else 0) + 2 * (v / 2) = v
    simp only [Nat.testBit_zero, decide_eq_true_eq]
    have hmod := Nat.mod_lt v (by decide : 0 < 2)
    have hdiv := Nat.div_add_mod v 2
    split <;> omega

/-- The Annex digit generator reconstructs every allowed integer displacement,
including both endpoints and the one-digit interval. -/
theorem intervalDigits_weighted (width v : ℕ) (hw : 0 < width) (hv : v ≤ width) :
    (∑ i, intervalWeights width i * (if intervalDigits width v i then 1 else 0)) = v := by
  let cutoff : ℕ := 2 ^ intervalLast width
  let last := intervalLastWeight width
  have hlow : cutoff ≤ width := cutoff_le_width hw
  have hhigh : width < cutoff * 2 := width_lt_twice_cutoff width
  have hl : last = width - cutoff + 1 := rfl
  have hlc : last ≤ cutoff := by omega
  have hrest : intervalRemaining width v < cutoff := by
    change (if cutoff ≤ v then v - last else v) < cutoff
    split <;> omega
  rw [Fin.sum_univ_castSucc]
  simp only [intervalWeights, intervalDigits, Fin.snoc_castSucc, Fin.snoc_last]
  rw [binaryValue _ _ hrest]
  by_cases h : cutoff ≤ v
  · have hlast : last ≤ v := hlc.trans h
    change (if cutoff ≤ v then v - last else v) + last * (if decide (cutoff ≤ v) then 1 else 0) = v
    simp [h, Nat.sub_add_cancel hlast]
  · change (if cutoff ≤ v then v - last else v) + last * (if decide (cutoff ≤ v) then 1 else 0) = v
    simp [h]

section Field

variable {F G G₂ : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  {u : ℕ}

/-- The socket consumes the same integer weights, cast into its scalar field. -/
def intervalBases (F : Type) [Field F] (width : ℕ) : DateRange.Digits (intervalLast width) F :=
  fun i => (intervalWeights width i : F)

theorem intervalBases_last_nonzero {p width : ℕ} [CharP F p] (hw : 0 < width) (hp : width < p) :
    intervalBases F width (Fin.last (intervalLast width)) ≠ 0 := by
  simp only [intervalBases, intervalWeights, Fin.snoc_last]
  intro hzero
  have hd := (CharP.cast_eq_zero_iff F p (intervalLastWeight width)).mp hzero
  exact (not_le_of_gt hp) ((Nat.le_of_dvd (intervalLastWeight_pos width) hd).trans
    (intervalLastWeight_le_width hw))

/-- The natural-number reconstruction transports to the field equation used
by the BBS/date holder. -/
theorem intervalBases_weighted (width v : ℕ) (hw : 0 < width) (hv : v ≤ width) :
    DateRange.weighted (intervalBases F width)
      (DateRange.Witness.mk (intervalDigits width v) (0 : F)).bit = (v : F) := by
  calc
    _ = ((∑ i, intervalWeights width i * (if intervalDigits width v i then 1 else 0) : ℕ) : F) := by
      rw [DateRange.weighted, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hb : intervalDigits width v i = true <;>
        simp [intervalBases, DateRange.Witness.bit, hb, smul_eq_mul]
    _ = (v : F) := congrArg (fun z : ℕ => (z : F)) (intervalDigits_weighted width v hw hv)

/-- Parameters obtained from the request the verifier checked. Both the lower
field cutoff and all weights are supplied by that same request. -/
def intervalParameters {p : ℕ} [CharP F p] (hchar : 2 ^ 32 ≤ p)
    (req : PackedDateRequest) (hreq : req.Accepted) (core : Statement F G G₂ u)
    (hY : core.Y₁ ≠ 0) : Parameters F G G₂ u (intervalLast req.width) where
  core := core
  Y₁_nonzero := hY
  lo := (req.lo : F)
  bases := intervalBases F req.width
  last_nonzero := intervalBases_last_nonzero (PackedDateRequest.width_pos hreq)
    ((PackedDateRequest.width_lt_profile_limit hreq).trans_le hchar)

/-- The presented commitment is shifted by the lower cutoff selected in the
same public request that determines the digit weights. -/
theorem intervalRangeStmt_cprime {p : ℕ} [CharP F p] (hchar : 2 ^ 32 ≤ p)
    (req : PackedDateRequest) (hreq : req.Accepted) (core : Statement F G G₂ u)
    (hY : core.Y₁ ≠ 0) (commitment : Nonzero G) :
    (rangeStmt (intervalParameters hchar req hreq core hY) commitment).Cprime =
      commitment.val - (req.lo : F) • core.Y₀ := rfl

/-- The actual prover digits for the packed integer carried at the designated
index of an issued BBS signature. -/
def intervalCredential (req : PackedDateRequest) (m : ℤ)
    (core : Witness F G u) : Credential F G u (intervalLast req.width) :=
  ⟨core, intervalDigits req.width (req.offset m)⟩

/-- A valid issued witness at the designated message index, an accepted
packed date request, and the inclusive bounds give a valid joint credential. -/
theorem intervalCredential_valid {p : ℕ} [CharP F p] (hchar : 2 ^ 32 ≤ p)
    (req : PackedDateRequest) (hreq : req.Accepted) (core : Statement F G G₂ u)
    (hY : core.Y₁ ≠ 0) (issued : Witness F G u) (hIssued : Issued core issued)
    (m : ℤ) (hlo : (req.lo : ℤ) ≤ m) (hhi : m ≤ (req.hi : ℤ))
    (hMessage : issued.msg core.index = (m : F)) :
    ValidCredential (intervalParameters hchar req hreq core hY) (intervalCredential req m issued) := by
  refine ⟨hIssued, ?_⟩
  change DateRange.weighted (intervalBases F req.width)
    (DateRange.Witness.mk (intervalDigits req.width (req.offset m)) (0 : F)).bit =
      issued.msg core.index - (req.lo : F)
  rw [intervalBases_weighted req.width (req.offset m) (PackedDateRequest.width_pos hreq)
    (PackedDateRequest.offset_le_width hreq hhi), hMessage]
  have hc : ((req.offset m : ℕ) : ℤ) = m - (req.lo : ℤ) := Int.toNat_sub_of_le hlo
  simpa only [Int.cast_natCast, Int.cast_sub] using congrArg (fun z : ℤ => (z : F)) hc

/-- The two digit vectors of an unlinkability challenge can be derived
independently from their issued packed dates and the same public request.
The verifier's setup and the prover's window check accept for both. -/
theorem intervalCredentials_admissible {p : ℕ} [CharP F p] (hchar : 2 ^ 32 ≤ p)
    (req : PackedDateRequest) (minWindow : ℕ) (hWindow : req.WindowAccepted minWindow)
    (core : Statement F G G₂ u) (hY : core.Y₁ ≠ 0)
    (left right : Witness F G u) (hLeft : Issued core left) (hRight : Issued core right)
    (leftDate rightDate : ℤ)
    (hLeftLo : (req.lo : ℤ) ≤ leftDate) (hLeftHi : leftDate ≤ (req.hi : ℤ))
    (hRightLo : (req.lo : ℤ) ≤ rightDate) (hRightHi : rightDate ≤ (req.hi : ℤ))
    (hLeftMessage : left.msg core.index = (leftDate : F))
    (hRightMessage : right.msg core.index = (rightDate : F)) :
    req.setup = some (req.lo, req.hi) ∧ req.checkWindow minWindow = true ∧
      admissible (intervalParameters hchar req hWindow.1 core hY) ()
        (intervalCredential req leftDate left) (intervalCredential req rightDate right) := by
  exact ⟨(req.setup_eq_some_iff _ _).mpr ⟨hWindow.1, rfl, rfl⟩,
    (req.checkWindow_eq_true_iff minWindow).mpr hWindow,
    intervalCredential_valid hchar req hWindow.1 core hY left hLeft leftDate hLeftLo hLeftHi hLeftMessage,
    intervalCredential_valid hchar req hWindow.1 core hY right hRight rightDate hRightLo hRightHi hRightMessage⟩

end Field

end Socket.BbsDate.Profile
