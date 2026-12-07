-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SignatureSaltPrivacy

/-! # Fresh independent attempts until the device signs

An attempt returns either the full success or the instruction to retry. The
first-success measure sums the disjoint success cases over the number of earlier
failures. Positive single-attempt success gives a probability measure. The
comparison with a cutoff accounts for the cutoff's observable `none`.
-/

namespace DeviceBinding.SignatureRetry

open OracleComp OracleSpec ENNReal MeasureTheory

variable {A : Type}

/-- The probability of requesting a fresh attempt. -/
noncomputable def failureMass (attempt : ProbComp (Option A)) : ℝ≥0∞ :=
  Pr{let x ← attempt}[x = none]

theorem failureMass_le_one (attempt : ProbComp (Option A)) : failureMass attempt ≤ 1 :=
  prEvent_le_one _

/-- A cutoff aborts exactly when every fresh attempt has failed. -/
theorem capped_failureMass (attempt : ProbComp (Option A)) (n : Nat) :
    failureMass (cappedDeviceSignature attempt n) = failureMass attempt ^ n := by
  induction n with
  | zero => simp [failureMass, cappedDeviceSignature]
  | succ n ih =>
    unfold failureMass at ih ⊢
    unfold cappedDeviceSignature
    rw [prEvent_bind_eq_mul_of_unique (x := none) (y := none), ih, pow_succ']
    intro x _ hx
    cases x
    · rfl
    · simp at hx

section Measure

variable [MeasurableSpace (Option A)] [DiscreteMeasurableSpace (Option A)]

/-- The law of a single successful attempt with its original probability mass. -/
noncomputable def accepted (attempt : ProbComp (Option A)) : Measure (Option A) :=
  (𝒟[attempt]).restrict ({none} : Set (Option A))ᶜ

private theorem failureMass_measure (attempt : ProbComp (Option A)) :
    failureMass attempt = (𝒟[attempt]) {none} :=
  prEvent_eq_evalDist_of_discrete _ _

@[simp] theorem accepted_univ (attempt : ProbComp (Option A)) :
    accepted attempt Set.univ = 1 - failureMass attempt := by
  rw [accepted, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  rw [failureMass, ← prEvent_not_eq_one_sub, prEvent_eq_evalDist_of_discrete]
  rfl

/-- The subprobability law of the first successful result. Its summand at `j`
is the law for exactly `j` independent failures followed by success. -/
noncomputable def eventual (attempt : ProbComp (Option A)) : Measure (Option A) :=
  Measure.sum fun j : Nat => failureMass attempt ^ j • accepted attempt

omit [DiscreteMeasurableSpace (Option A)] in
/-- At positive success mass, conditioning one attempt on success gives the
first-success law. -/
theorem eventual_eq_conditional (attempt : ProbComp (Option A)) :
    eventual attempt = (1 - failureMass attempt)⁻¹ • accepted attempt := by
  ext s hs
  simp only [eventual, Measure.sum_apply _ hs, smul_apply, smul_eq_mul]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]

@[simp] theorem eventual_none (attempt : ProbComp (Option A)) : eventual attempt {none} = 0 := by
  rw [eventual_eq_conditional, smul_apply, accepted, Measure.restrict_apply MeasurableSet.of_discrete]
  simp

/-- Positive success gives almost sure first success. If success has mass zero,
all finite stopping cases have mass zero. -/
theorem eventual_univ (attempt : ProbComp (Option A)) (h : failureMass attempt < 1) :
    eventual attempt Set.univ = 1 := by
  rw [eventual_eq_conditional, smul_apply, smul_eq_mul, accepted_univ]
  exact ENNReal.inv_mul_cancel (tsub_pos_of_lt h).ne' (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)

theorem eventual_univ_of_no_success (attempt : ProbComp (Option A)) (h : failureMass attempt = 1) :
    eventual attempt Set.univ = 0 := by
  rw [eventual_eq_conditional, smul_apply, accepted_univ, h, tsub_self]
  simp

omit [DiscreteMeasurableSpace (Option A)] in
private theorem accepted_eq_smul_eventual (attempt : ProbComp (Option A))
    (h : failureMass attempt < 1) :
    accepted attempt = (1 - failureMass attempt) • eventual attempt := by
  rw [eventual_eq_conditional, smul_smul, ENNReal.mul_inv_cancel, one_smul]
  · exact (tsub_pos_of_lt h).ne'
  · exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self

private theorem evalDist_split (attempt : ProbComp (Option A)) :
    𝒟[attempt] = failureMass attempt • Measure.dirac none + accepted attempt := by
  rw [accepted, failureMass_measure, ← Measure.restrict_singleton]
  exact (Measure.restrict_add_restrict_compl MeasurableSet.of_discrete).symm

private theorem evalDist_capped_succ (attempt : ProbComp (Option A)) (n : Nat) :
    𝒟[cappedDeviceSignature attempt (n + 1)] =
      failureMass attempt • 𝒟[cappedDeviceSignature attempt n] + accepted attempt := by
  let g : Option A → ProbComp (Option A)
    | none => cappedDeviceSignature attempt n
    | some a => pure (some a)
  let k (a : Option A) := 𝒟[g a]
  have hs : (accepted attempt).bind k = accepted attempt := by
    refine (Measure.bind_congr_right (g := Measure.dirac) ?_).trans Measure.bind_dirac
    filter_upwards [ae_restrict_mem (μ := 𝒟[attempt])
      (s := ({none} : Set (Option A))ᶜ) MeasurableSet.of_discrete] with a ha
    cases a with
    | none => exact (ha (by simp)).elim
    | some a => exact evalDist_pure (some a)
  have hk : Measurable k := Measurable.of_discrete
  have he : 𝒟[cappedDeviceSignature attempt (n + 1)] = (𝒟[attempt]).bind k := by
    change 𝒟[attempt >>= g] = (𝒟[attempt]).bind k
    exact evalDist_bind attempt g Measurable.of_discrete
  rw [he, evalDist_split attempt]
  ext s hs'
  rw [Measure.bind_apply hs' hk.aemeasurable, lintegral_add_measure, lintegral_smul_measure,
    lintegral_dirac' _ Measurable.of_discrete, ← Measure.bind_apply hs' hk.aemeasurable, hs,
    add_apply, smul_apply]

private theorem cutoff_coeff {p : ℝ≥0∞} (hp : p ≤ 1) (n : Nat) :
    p * (1 - p ^ n) + (1 - p) = 1 - p ^ (n + 1) := by
  rw [ENNReal.mul_sub (fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top hp), mul_one, pow_succ']
  have hn : p * p ^ n ≤ p := mul_le_of_le_one_right' (pow_le_one₀ zero_le hp)
  have hs : p * p ^ n ≤ 1 := hn.trans hp
  apply (ENNReal.add_left_inj (a := p * p ^ n) (ne_top_of_le_ne_top ENNReal.one_ne_top hs)).mp
  rw [add_right_comm, tsub_add_cancel_of_le hn, add_comm p, tsub_add_cancel_of_le hp,
    tsub_add_cancel_of_le hs]

/-- The exact cutoff law. Its successful part is the first-success law scaled
by the chance that the first success was within the cutoff. -/
theorem evalDist_capped_eq (attempt : ProbComp (Option A)) (h : failureMass attempt < 1) (n : Nat) :
    𝒟[cappedDeviceSignature attempt n] = failureMass attempt ^ n • Measure.dirac none +
      (1 - failureMass attempt ^ n) • eventual attempt := by
  induction n with
  | zero => simp [cappedDeviceSignature, evalDist_pure]
  | succ n ih =>
    rw [evalDist_capped_succ, ih, smul_add, smul_smul, smul_smul, accepted_eq_smul_eventual attempt h,
      add_assoc, ← add_smul, cutoff_coeff h.le, ← pow_succ']

private theorem absDiff_mix_le {p a b : ℝ≥0∞} (hp : p ≤ 1) (ha : a ≤ 1) (hb : b ≤ 1) :
    ENNReal.absDiff (p * a + (1 - p) * b) b ≤ p := by
  refine ENNReal.absDiff_le_iff.mpr ⟨?_, ?_⟩
  · calc
      p * a + (1 - p) * b ≤ p + b :=
        add_le_add (mul_le_of_le_one_right' ha) (mul_le_of_le_one_left' tsub_le_self)
      _ = b + p := add_comm _ _
  · calc
      b = (1 - p + p) * b := by rw [tsub_add_cancel_of_le hp, one_mul]
      _ = (1 - p) * b + p * b := add_mul _ _ _
      _ ≤ (1 - p) * b + p := add_le_add_right (mul_le_of_le_one_right' hb) _
      _ ≤ p * a + (1 - p) * b + p := by
        rw [add_assoc]
        exact le_add_left le_rfl

/-- The cutoff and first-success law are exactly one cutoff-failure mass apart.
The event consisting only of `none` witnesses equality. -/
theorem capped_eventual_tv (attempt : ProbComp (Option A)) (h : failureMass attempt < 1) (n : Nat) :
    (𝒟[cappedDeviceSignature attempt n]).statEDist (eventual attempt) = failureMass attempt ^ n := by
  apply le_antisymm
  · rw [Measure.statEDist, evalDist_capped_eq attempt h]
    refine iSup_le fun s => ?_
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    have hdirac : (Measure.dirac (none : Option A)) (s : Set (Option A)) ≤ 1 :=
      (measure_mono (Set.subset_univ _)).trans_eq (by simp)
    have hs : eventual attempt s ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq (eventual_univ attempt h)
    exact absDiff_mix_le (pow_le_one₀ zero_le h.le) hdirac hs
  · have hs := Measure.absDiff_apply_le_statEDist (𝒟[cappedDeviceSignature attempt n]) (eventual attempt)
      (s := {none}) MeasurableSet.of_discrete
    rwa [← failureMass_measure, capped_failureMass, eventual_none, ENNReal.absDiff_zero_right] at hs

/-- With positive success, the finite-cutoff laws converge in total variation
to the first-success law. -/
theorem capped_eventual_tendsto (attempt : ProbComp (Option A)) (h : failureMass attempt < 1) :
    Filter.Tendsto (fun n => (𝒟[cappedDeviceSignature attempt n]).statEDist (eventual attempt))
      Filter.atTop (nhds 0) := by
  simpa only [capped_eventual_tv attempt h] using ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h

/-- Run the first-success law through an arbitrary unchanged randomized
continuation, after sampling the state that fixes the attempt law. -/
noncomputable def eventualThen {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (pre : ProbComp X) (attempt : X → ProbComp (Option A))
    (post : X → Option A → ProbComp Y) : Measure Y :=
  (𝒟[pre]).bind fun x => (eventual (attempt x)).bind fun a => 𝒟[post x a]

/-- The state-dependent tail cost of removing a cutoff is its expectation
under the original prefix. The continuation can observe the cutoff abort. -/
theorem cappedThen_eventual_tv {X Y : Type} [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Y]
    (pre : ProbComp X) (attempt : X → ProbComp (Option A)) (post : X → Option A → ProbComp Y)
    (n : Nat) (h : ∀ᵐ x ∂𝒟[pre], failureMass (attempt x) < 1) :
    (𝒟[pre >>= fun x => cappedDeviceSignature (attempt x) n >>= post x]).statEDist
      (eventualThen pre attempt post) ≤ ∫⁻ x, failureMass (attempt x) ^ n ∂𝒟[pre] := by
  rw [evalDist_bind _ _ Measurable.of_discrete, eventualThen]
  refine Measure.statEDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable _ ?_
  filter_upwards [h] with x hx
  rw [evalDist_bind _ _ Measurable.of_discrete, ← capped_eventual_tv (attempt x) hx n]
  exact Measure.statEDist_bind_le _ _ _ Measurable.of_discrete

/-- A terminating attempt law almost surely makes its continuation available. -/
theorem eventualThen_univ {X Y : Type} [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace Y]
    (pre : ProbComp X) (attempt : X → ProbComp (Option A)) (post : X → Option A → ProbComp Y)
    (h : ∀ᵐ x ∂𝒟[pre], failureMass (attempt x) < 1) : eventualThen pre attempt post Set.univ = 1 := by
  rw [eventualThen, Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
  calc
    _ = ∫⁻ _ : X, 1 ∂𝒟[pre] := by
      apply lintegral_congr_ae
      filter_upwards [h] with x hx
      rw [Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
      simp only [evalDist_apply_univ_eq_one, lintegral_const, one_mul, eventual_univ (attempt x) hx]
    _ = 1 := by rw [lintegral_const, evalDist_apply_univ_eq_one, mul_one]

end Measure

private theorem failureMass_map {A B : Type} (f : A → B) (attempt : ProbComp (Option A)) :
    failureMass (Option.map f <$> attempt) = failureMass attempt := by
  unfold failureMass
  rw [prEvent_map]
  exact prEvent_congr _ _ _ (by intro a; cases a <;> simp)

/-- The nonzero-representative failure budget for an honest randomized raw signer. -/
noncomputable def chordBudget : ℝ≥0∞ := 8 / ((p256Order - 5 : Nat) : ℝ≥0∞)

private theorem failureMass_nonzero {d h : P256Scalar} (hd : d ≠ 0) (hh : h ≠ 0) :
    failureMass (deviceSignatureAttemptWithScale d h) ≤ chordBudget := by
  let : MeasurableSpace (Option P256Point) := ⊤
  rw [← failureMass_map Prod.fst, deviceSignatureAttemptWithScale_projection, failureMass]
  refine (prEvent_le_prEvent_add_measureETVDist _ (idealDeviceSignaturePointAttempt h)
    (· = none) Measurable.of_discrete).trans ?_
  rw [show Pr{let x ← idealDeviceSignaturePointAttempt h}[x = none] = 0 by
    simp [idealDeviceSignaturePointAttempt, hh], zero_add]
  exact deviceSignaturePointAttempt_tv hd h

/-- The zero-representative fraction is exact for the fixed message function
and digest. Conditional on a usable representative, the established raw
signer comparison bounds the extra failure probability by `chordBudget`. -/
theorem saltedSignatureWithScale_failure_le {d : P256Scalar} (hd : d ≠ 0)
    (message : DeviceSignatureSalt → ByteArray) (digest : ByteArray → BindingDigest) :
    let α := zeroRepresentativeMass message digest
    failureMass (saltedSignatureWithScale d message digest) ≤ α + chordBudget * (1 - α) := by
  classical
  let m (salt : DeviceSignatureSalt) := deviceSignatureRepresentative (digest (message salt))
  let bad (salt : DeviceSignatureSalt) := m salt = 0
  let weight (salt : DeviceSignatureSalt) := Pr{let x ← $ᵗ DeviceSignatureSalt}[x = salt]
  let z (salt : DeviceSignatureSalt) := if bad salt then weight salt else 0
  let nz (salt : DeviceSignatureSalt) := if ¬ bad salt then weight salt else 0
  intro α
  have hz : (∑' salt, z salt) = α := (prEvent_eq_tsum_ite ($ᵗ DeviceSignatureSalt) bad).symm
  have hnz : (∑' salt, nz salt) = 1 - α :=
    (prEvent_eq_tsum_ite ($ᵗ DeviceSignatureSalt) (fun salt => ¬ bad salt)).symm.trans
      (prEvent_not_eq_one_sub _ _)
  unfold failureMass saltedSignatureWithScale
  rw [prEvent_bind_eq_tsum]
  calc
    _ ≤ ∑' salt, (z salt + chordBudget * nz salt) := by
      apply tsum_le_tsum
      intro salt
      change weight salt * failureMass (Option.map (salt, ·) <$> deviceSignatureAttemptWithScale d (m salt)) ≤ _
      rw [failureMass_map]
      by_cases h : bad salt
      · simp only [z, nz, h, ↓reduceIte, not_true_eq_false, mul_zero, add_zero]
        exact mul_le_of_le_one_right' (failureMass_le_one _)
      · simp only [z, nz, h, ↓reduceIte, not_false_eq_true, zero_add]
        rw [mul_comm chordBudget]
        gcongr
        exact failureMass_nonzero hd h
    _ = _ := by rw [tsum_add, ENNReal.tsum_mul_left, hz, hnz]

private theorem chordBudget_lt_one : chordBudget < 1 := by
  rw [chordBudget, ENNReal.div_lt_iff (Or.inr (by norm_num)) (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
  exact_mod_cast (show 8 < p256Order - 5 by decide)

/-- Any positive fraction of salts with nonzero representatives suffices
for almost-sure completion under the checked fresh raw signing policy. -/
theorem saltedSignatureWithScale_positive {d : P256Scalar} (hd : d ≠ 0)
    (message : DeviceSignatureSalt → ByteArray) (digest : ByteArray → BindingDigest)
    (h : zeroRepresentativeMass message digest < 1) :
    failureMass (saltedSignatureWithScale d message digest) < 1 := by
  let α := zeroRepresentativeMass message digest
  have hs : chordBudget * (1 - α) < 1 - α := by
    simpa only [one_mul] using ENNReal.mul_lt_mul_left (tsub_pos_of_lt h).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) chordBudget_lt_one
  calc
    _ ≤ α + chordBudget * (1 - α) := saltedSignatureWithScale_failure_le hd message digest
    _ < α + (1 - α) := ENNReal.add_lt_add_left (ne_top_of_le_ne_top ENNReal.one_ne_top h.le) hs
    _ = 1 := by rw [add_comm, tsub_add_cancel_of_le h.le]

/-- A fixed digest assigning zero representatives to every possible salt
causes the actual raw signer stage to retry forever. -/
theorem saltedSignatureWithScale_no_success {d : P256Scalar} (hd : d ≠ 0)
    (message : DeviceSignatureSalt → ByteArray) (digest : ByteArray → BindingDigest)
    (h : zeroRepresentativeMass message digest = 1) :
    failureMass (saltedSignatureWithScale d message digest) = 1 := by
  let rep (salt : DeviceSignatureSalt) := deviceSignatureRepresentative (digest (message salt))
  have allZero (salt : DeviceSignatureSalt) : rep salt = 0 := by
    by_contra hn
    have hp := (prEvent_pos_iff ($ᵗ DeviceSignatureSalt) (fun s => ¬ rep s = 0)).2
      ⟨salt, by simp [support_uniformSample], hn⟩
    rw [prEvent_not_eq_one_sub] at hp
    change 0 < 1 - zeroRepresentativeMass message digest at hp
    simp [h] at hp
  apply prEvent_eq_one_of_forall_mem_support
  intro out ho
  rw [saltedSignatureWithScale, mem_support_bind_iff] at ho
  obtain ⟨salt, _, ho⟩ := ho
  rw [support_map] at ho
  obtain ⟨none | ⟨K, scale⟩, hraw, rfl⟩ := ho
  · rfl
  · obtain ⟨_, _, _, _, hn, _⟩ := deviceSignatureAttemptWithScale_supported hd hraw
    exact (hn (allZero salt)).elim

/-- The termination test for the honest raw signer depends only on whether
some salt can give a nonzero representative under the fixed digest. -/
theorem saltedSignatureWithScale_positive_iff {d : P256Scalar} (hd : d ≠ 0)
    (message : DeviceSignatureSalt → ByteArray) (digest : ByteArray → BindingDigest) :
    failureMass (saltedSignatureWithScale d message digest) < 1 ↔ zeroRepresentativeMass message digest < 1 := by
  refine ⟨fun h => ?_, saltedSignatureWithScale_positive hd message digest⟩
  by_contra! hAll
  have hOne : zeroRepresentativeMass message digest = 1 := le_antisymm (prEvent_le_one _) hAll
  rw [saltedSignatureWithScale_no_success hd message digest hOne] at h
  exact (lt_irrefl _ h)

end DeviceBinding.SignatureRetry
