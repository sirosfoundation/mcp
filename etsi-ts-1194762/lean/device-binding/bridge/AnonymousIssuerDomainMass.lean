-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerFirstCall
import DeviceBinding.SharedShaNativeTargets
import DeviceBinding.SharedShaScalarLift

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime.IssuerReceipt
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open ENNReal

set_option exponentiation.threshold 1024
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
variable {L limbs N : Nat}


/-- Largest possible mass of one BBS residue under uniform 48-byte reduction.
The numerator is the ceiling of 2^384 divided by the BLS group order. -/
noncomputable def numeratorLoss : ℝ≥0∞ :=
  (((2 ^ 384 - 1) / bbsScalarOrder + 1 : ℕ) : ℝ≥0∞) / (2 ^ 384 : ℝ≥0∞)

theorem numeratorLoss_le : numeratorLoss ≤ (2 ^ 254 : ℝ≥0∞)⁻¹ := by
  have bound : (2 ^ 384 - 1) / bbsScalarOrder + 1 ≤ 2 ^ 130 := by decide
  unfold numeratorLoss
  refine (ENNReal.div_le_div_right (Nat.cast_le.mpr bound) _).trans ?_
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_div, ENNReal.toReal_inv]

/-- The nonzero domain generator allows at most one domain to cancel the
rest of this fixed signed vector. -/
theorem numerator_unique (base : BbsEphRequest limbs N L) (Q : base.generators.Q1 ≠ 0)
    (m : Fin L → BLSScalar) {d e : BLSScalar}
    (hd : Bm base.generators d m = 0) (he : Bm base.generators e m = 0) : d = e := by
  apply smul_left_injective BLSScalar Q
  unfold Bm at hd he
  exact add_left_cancel (add_right_cancel (hd.trans he.symm))

/-- The omitted low half of the second SHA reply is independent padding. -/
private def pairSplit : BindingDigest × BindingDigest ≃ Word48 × Prefix128 :=
  let halves : BindingDigest ≃ Prefix128 × Prefix128 :=
    (finCongr (show 2 ^ 256 = (2 ^ 128) * (2 ^ 128) by rw [← Nat.pow_add])).trans finProdFinEquiv.symm
  (Equiv.prodCongr (Equiv.refl _) halves).trans (Equiv.prodAssoc _ _ _).symm

theorem pair_word_mass (p : FieldWord → Prop) :
    Pr{let pair ← ($ᵗ (BindingDigest × BindingDigest))}[p (toFieldWord (output pair.1 pair.2))] =
      Pr{let w ← ($ᵗ FieldWord)}[p w] := by
  have projection := (uniform_projection_of_equiv pairSplit).prEvent_eq (fun w => p (toFieldWord w))
  rw [prEvent_map, ← JointRouter.uniformWord.prEvent_eq, prEvent_map] at projection
  have split (t : BindingDigest × BindingDigest) : (pairSplit t).1 = output t.1 t.2 := by
    apply Prod.ext rfl
    apply Fin.ext
    rfl
  simpa only [split, Equiv.apply_symm_apply] using projection

theorem residue_mass (y : BbsResidue) :
    Pr{let w ← ($ᵗ FieldWord)}[residueOf w = y] ≤ numeratorLoss := by
  have count : (Finset.univ.filter (fun w : FieldWord => residueOf w = y)).card = scalarMaxQuot y + 1 := by
    rw [← Fintype.card_subtype]
    simpa only [Fintype.card_fin] using (Fintype.card_congr (scalarQuotEquiv y)).symm
  rw [SampleableType.prEvent_uniformSample, count, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.add_le_add_right
    (Nat.div_le_div_right (Nat.sub_le (2 ^ 384 - 1) y.val)) 1)) _

private theorem residue_eq {u v : FieldWord}
    (eq : (bbsScalarView u : BLSScalar) = (bbsScalarView v : BLSScalar)) : residueOf u = residueOf v := by
  have value (w : FieldWord) : (bbsScalarView w : BLSScalar).val = bbsScalarView w :=
    ZMod.val_natCast_of_lt (show bbsScalarView w < blsOrder from Nat.mod_lt _ (by decide : 0 < bbsScalarOrder))
  apply Fin.ext
  exact (value u).symm.trans ((congrArg ZMod.val eq).trans (value v))

/-- This loss concerns the numerator only, for a vector fixed before the
two fresh expansion replies. It does not charge a prior table hit. -/
theorem numerator_mass (base : BbsEphRequest limbs N L) (Q : base.generators.Q1 ≠ 0)
    (m : Fin L → BLSScalar) :
    Pr{let pair ← ($ᵗ (BindingDigest × BindingDigest))}[
      Bm base.generators (bbsScalarView (toFieldWord (output pair.1 pair.2)) : BLSScalar) m = 0] ≤
      numeratorLoss := by
  let bad (w : FieldWord) := Bm base.generators (bbsScalarView w : BLSScalar) m = 0
  rw [pair_word_mass bad]
  by_cases existsBad : ∃ w, bad w
  · obtain ⟨v,hv⟩ := existsBad
    refine (prEvent_mono _ bad (fun w => residueOf w = residueOf v) ?_).trans (residue_mass _)
    intro w hw
    exact residue_eq (numerator_unique base Q m hw hv)
  · exact (prEvent_eq_zero_of_forall_not _ bad (fun w hw => existsBad ⟨w,hw⟩)).trans_le zero_le

end DeviceBinding.AnonymousEnrollment.Search.Runtime.IssuerReceipt
