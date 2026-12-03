-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.P256Usable
import DeviceBinding.ParsedVerifier
import Socket.Proofs.Priv.Stat

/-! # The public nonce point from randomized P-256 signing

The device returns the raw ECDSA scalar `s`; the prover publishes the signed
point reconstructed from that scalar. This file treats the typed signature
stage, including the zero representative and the equal-x chord retry.
-/

namespace DeviceBinding

open OracleComp OracleSpec ENNReal MeasureTheory

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

private noncomputable def draw {A : Type} (S : Finset A) (hS : S.Nonempty) : ProbComp ↥S :=
  @uniformSample ↥S (SampleableType.finsetCoe S hS)

private theorem prEvent_draw {A : Type} (S : Finset A) (hS : S.Nonempty)
    (p : ↥S → Prop) [DecidablePred p] :
    Pr{let x ← draw S hS}[p x] = ((Finset.univ.filter p).card : ℝ≥0∞) / S.card := by
  let _ := SampleableType.finsetCoe S hS
  unfold draw
  rw [SampleableType.prEvent_uniformSample, Fintype.card_coe]

/-- Couple a uniform set and a uniform subset by swapping the two sampled
coordinates when the first lies in the subset. The swap is an involution. -/
private theorem uniformSubsetMap_le {A V : Type} [MeasurableSpace V]
    (B U : Finset A) (hU : U.Nonempty) (hB : B.Nonempty) (hUB : U ⊆ B)
    (real : ↥U → V) (ideal : ↥B → V) (bad : ↥B → Prop)
    (hgood : ∀ b : ↥B, ¬ bad b → ∃ hu : b.val ∈ U, real ⟨b.val, hu⟩ = ideal b) :
    measureETVDist (real <$> draw U hU) (ideal <$> draw B hB) ≤
      Pr{let b ← draw B hB}[bad b] := by
  classical
  let : SampleableType ↥B := SampleableType.finsetCoe B hB
  let : SampleableType ↥U := SampleableType.finsetCoe U hU
  let : MeasurableSpace (↥B × ↥U) := ⊤
  let e (z : ↥B × ↥U) : ↥B × ↥U :=
    if hu : z.1.val ∈ U then (⟨z.2.val, hUB z.2.property⟩, ⟨z.1.val, hu⟩) else z
  have he : Function.Involutive e := by
    rintro ⟨b, u⟩
    by_cases h : b.val ∈ U
    · simp [e, h, u.property]
    · simp [e, h]
  let pair := ($ᵗ (↥B × ↥U))
  have hfst : (fun z : ↥B × ↥U => ideal z.1) <$> pair =ᵈ ideal <$> draw B hB := by
    refine EvalDistEq.of_forall_prEvent_eq fun p => ?_
    simp only [prEvent_map, pair, draw]
    exact SampleableType.prEvent_uniformSample_fst (β := ↥U) (fun x : ↥B => p (ideal x))
  have hsnd : (fun z : ↥B × ↥U => real z.2) <$> pair =ᵈ real <$> draw U hU := by
    refine EvalDistEq.of_forall_prEvent_eq fun p => ?_
    simp only [prEvent_map, pair, draw]
    rw [← SampleableType.prEvent_uniformSample_equiv (Equiv.prodComm ↥U ↥B)]
    exact SampleableType.prEvent_uniformSample_fst (β := ↥B) (fun x : ↥U => p (real x))
  have hr : (fun z => real (e z).2) <$> pair =ᵈ real <$> draw U hU := by
    rw [show (fun z => real (e z).2) <$> pair = (fun z => real z.2) <$> (e <$> pair) by
      rw [Functor.map_map]]
    exact ((SampleableType.map_uniformSample_evalDistEq_of_bijective he.bijective).map _).trans hsnd
  rw [← Socket.measureETVDist_congr hr hfst]
  have h := measureETVDist_map_le_map_add_prEvent_bad pair pair id
    (fun z => real (e z).2) (fun z => ideal z.1) (fun z => bad z.1) (by
      intro a b hab hb
      subst b
      obtain ⟨hu, eq⟩ := hgood a.1 hb
      simpa only [id, e, dite_eq_left hu] using eq)
  simpa only [id_map, measureETVDist_self, zero_add, pair, draw,
    SampleableType.prEvent_uniformSample_fst] using h

/-- Nonzero scalar choices whose points satisfy the exact verifier's public
nonce-point checks. The set is independent of the device key and message. -/
noncomputable def publicNonceScalars : Finset P256Scalar := by
  classical
  exact Finset.univ.filter fun k => k ≠ 0 ∧ p256XModOrder (k • p256Generator) ≠ 0

private theorem publicNonceScalars_lower : p256Order - 5 ≤ publicNonceScalars.card := by
  classical
  let bad := insert (0 : P256Scalar) (p256NonceFiber 0)
  have hcover : (Finset.univ : Finset P256Scalar) ⊆ publicNonceScalars ∪ bad := by
    intro u _
    by_cases hu : u = 0
    · simp [bad, hu]
    by_cases hr : p256XModOrder (u • p256Generator) = 0
    · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hr⟩))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, hr⟩)
  have hc := (Finset.card_le_card hcover).trans (Finset.card_union_le ..)
  have hb : bad.card ≤ 5 := (Finset.card_insert_le ..).trans
    (Nat.add_le_add_right (p256NonceFiber_card 0) 1)
  rw [Finset.card_univ, ZMod.card] at hc
  omega

private theorem publicNonceScalars_nonempty : publicNonceScalars.Nonempty :=
  Finset.card_pos.mp ((by decide : 0 < p256Order - 5).trans_le publicNonceScalars_lower)

private noncomputable abbrev usable (d h : P256Scalar) := Signing.usableNonces p256XModOrder p256Generator d h

private theorem usable_nonempty {d h : P256Scalar} (hd : d ≠ 0) : (usable d h).Nonempty := by
  have hnonempty := (by decide : 0 < p256Order - 9).trans_le (p256_usableNonces_lower d h hd)
  rw [Fintype.card_coe] at hnonempty
  exact Finset.card_pos.mp hnonempty

private theorem usable_iff {d h k : P256Scalar} : k ∈ usable d h ↔
    Signing.NonceUsable p256XModOrder p256Generator d h k := by
  classical
  simp [usable, Signing.usableNonces]

private theorem usable_subset (d h : P256Scalar) : usable d h ⊆ publicNonceScalars := by
  intro k hk
  have hu := usable_iff.mp hk
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.1, hu.2.2.1⟩

/-- The nonce point reconstructed from the honest raw ECDSA signature. -/
noncomputable def signedNoncePoint (d h : P256Scalar) : ProbComp (Option P256Point) :=
  (Option.map (Signing.verificationPoint p256Generator (d • p256Generator) h)) <$>
    Signing.randomizedSign p256XModOrder p256Generator d h

/-- Sample an eligible P-256 generator multiple uniformly, independently of
both the secret key and the message representative. -/
noncomputable def idealNoncePoint : ProbComp P256Point :=
  (fun k : ↥publicNonceScalars => k.val • p256Generator) <$>
    draw publicNonceScalars publicNonceScalars_nonempty

private theorem signedNoncePoint_eq {d h : P256Scalar} (hd : d ≠ 0) :
    signedNoncePoint d h = (fun k : ↥(usable d h) => some (k.val • p256Generator)) <$>
      draw (usable d h) (usable_nonempty hd) := by
  unfold signedNoncePoint Signing.randomizedSign
  simp only [dite_eq_left (usable_nonempty hd), draw, map_eq_bind_pure_comp, bind_assoc]
  refine bind_congr fun k => ?_
  simp only [Function.comp_apply, pure_bind, Option.map_some, Signing.signatureFromNonce_point
    p256XModOrder p256Generator d h k.val (usable_iff.mp k.property)]

private theorem publicNonceScalars_prEvent_fiber (r : P256Scalar) :
    Pr{let k ← draw publicNonceScalars publicNonceScalars_nonempty}[p256XModOrder (k.val • p256Generator) = r] ≤
      4 / ((p256Order - 5 : Nat) : ℝ≥0∞) := by
  classical
  let event (k : ↥publicNonceScalars) := p256XModOrder (k.val • p256Generator) = r
  have hc : (Finset.univ.filter event).card ≤ 4 := by
    apply le_trans _ (p256NonceFiber_card r)
    apply Finset.card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp k.property).2.1,
      (Finset.mem_filter.mp hk).2⟩
  have hcount := prEvent_draw publicNonceScalars publicNonceScalars_nonempty event
  change Pr{let k ← draw publicNonceScalars publicNonceScalars_nonempty}[event k] ≤ _
  rw [hcount]
  calc
    _ ≤ 4 / (publicNonceScalars.card : ℝ≥0∞) := ENNReal.div_le_div_right (by exact_mod_cast hc) _
    _ ≤ _ := ENNReal.div_le_div_left (by exact_mod_cast publicNonceScalars_lower) _

/-- An eligible ideal nonce point has at most one generator scalar preimage. -/
theorem idealNoncePoint_atom_le (K : P256Point) :
    Pr{let x ← idealNoncePoint}[x = K] ≤ 1 / ((p256Order - 5 : Nat) : ℝ≥0∞) := by
  classical
  let event (k : ↥publicNonceScalars) := k.val • p256Generator = K
  have hc : (Finset.univ.filter event).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    apply Subtype.ext
    have he := (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
    change a.val • p256Generator = b.val • p256Generator at he
    have hz : (a.val - b.val) • p256Generator = 0 := by rw [sub_smul, he, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right p256Generator_ne_zero)
  rw [idealNoncePoint, prEvent_map]
  change Pr{let k ← draw publicNonceScalars publicNonceScalars_nonempty}[event k] ≤ _
  rw [prEvent_draw]
  calc
    _ ≤ 1 / (publicNonceScalars.card : ℝ≥0∞) := ENNReal.div_le_div_right (by exact_mod_cast hc) _
    _ ≤ _ := ENNReal.div_le_div_left (by exact_mod_cast publicNonceScalars_lower) _

/-- Bound the ideal point's probability of matching any fixed prequery point. -/
theorem idealNoncePoint_known_le (known : List P256Point) :
    Pr{let x ← idealNoncePoint}[x ∈ known] ≤ known.length / ((p256Order - 5 : Nat) : ℝ≥0∞) := by
  classical
  refine (prEvent_mono _ _ (fun x => ∃ K ∈ known.toFinset, x = K) fun x hx =>
    ⟨x, List.mem_toFinset.mpr hx, rfl⟩).trans ?_
  refine (prEvent_exists_finset_le _ _ _).trans ?_
  calc
    _ ≤ ∑ _K ∈ known.toFinset, 1 / ((p256Order - 5 : Nat) : ℝ≥0∞) :=
      Finset.sum_le_sum fun K _ => idealNoncePoint_atom_le K
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    _ ≤ _ := ENNReal.div_le_div_right (by exact_mod_cast List.toFinset_card_le known) _

private theorem usable_of_not_bad {d h : P256Scalar} (hd : d ≠ 0) (k : ↥publicNonceScalars)
    (hgood : p256XModOrder (k.val • p256Generator) ≠ -h / d) : k.val ∈ usable d h := by
  obtain ⟨hn, hr⟩ := (Finset.mem_filter.mp k.property).2
  apply usable_iff.mpr
  refine ⟨hn, smul_ne_zero hn p256Generator_ne_zero, hr, div_ne_zero ?_ hn⟩
  intro hz
  exact hgood ((eq_div_iff hd).mpr (eq_neg_of_add_eq_zero_right hz))

/-- Raw randomized signing and the public point sampler are at total variation
at most `4/(n−5)`. The real distribution excludes the extra reduced
x-coordinate at which `s = 0`. Its explicit no-nonce result has zero mass. -/
theorem signedNoncePoint_tv {d h : P256Scalar} (hd : d ≠ 0) :
    letI : MeasurableSpace (Option P256Point) := ⊤
    measureETVDist (signedNoncePoint d h) (some <$> idealNoncePoint) ≤
      4 / ((p256Order - 5 : Nat) : ℝ≥0∞) := by
  let : MeasurableSpace (Option P256Point) := ⊤
  rw [signedNoncePoint_eq hd, idealNoncePoint, Functor.map_map]
  refine (uniformSubsetMap_le _ _ _ _ (usable_subset d h) _ _
    (fun k => p256XModOrder (k.val • p256Generator) = -h / d) ?_).trans
    (publicNonceScalars_prEvent_fiber _)
  intro k hgood
  exact ⟨usable_of_not_bad hd k hgood, rfl⟩

/-- Finite P-256 points with the same x-coordinate agree up to reflection. -/
theorem p256_affine_x_eq {P Q : P256Point} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hx : (p256Coordinates P).1 = (p256Coordinates Q).1) : P = Q ∨ P = -Q := by
  cases P with
  | zero => exact (hP rfl).elim
  | some x y hy =>
    cases Q with
    | zero => exact (hQ rfl).elim
    | some t z hz =>
      change x = t at hx
      subst t
      rcases p256Curve.Y_eq_of_X_eq hy.1 hz.1 rfl with he | he
      · left
        subst z
        rfl
      · right
        rw [WeierstrassCurve.Affine.Point.neg_some]
        rw [WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨rfl, he⟩

private theorem generator_mul_injective : Function.Injective
    (fun k : P256Scalar => k • p256Generator) := by
  intro a b eq
  change a • p256Generator = b • p256Generator at eq
  have hz : (a - b) • p256Generator = 0 := by rw [sub_smul, eq, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right p256Generator_ne_zero)

/-- The extra retry in `DeviceSignature` uses the full affine x-coordinate,
not its reduction modulo the scalar order. -/
def signatureChordExceptional (d h : P256Scalar) (K : P256Point) : Prop :=
  (p256Coordinates (deviceH p256_order_annihilates h K)).1 =
    (p256Coordinates (d • p256Generator)).1

private theorem signatureChordExceptional_fibers {d h : P256Scalar} {K : P256Point}
    (hd : d ≠ 0) (hh : h ≠ 0) (hr : p256XModOrder K ≠ 0)
    (he : signatureChordExceptional d h K) :
    p256XModOrder K = h / d ∨ p256XModOrder K = -h / d := by
  let r := p256XModOrder K
  have hH : deviceH p256_order_annihilates h K ≠ 0 :=
    smul_ne_zero (div_ne_zero hh hr) p256Generator_ne_zero
  have hQ : d • p256Generator ≠ 0 := smul_ne_zero hd p256Generator_ne_zero
  rcases p256_affine_x_eq hH hQ he with he | he
  · have hs : h / r = d := generator_mul_injective he
    exact Or.inl ((eq_div_iff hd).mpr (by simpa only [mul_comm] using ((div_eq_iff hr).mp hs).symm))
  · rw [← neg_smul] at he
    have hs : h / r = -d := generator_mul_injective he
    refine Or.inr ((eq_div_iff hd).mpr ?_)
    have he := (div_eq_iff hr).mp hs
    rw [neg_mul, mul_comm d r] at he
    linear_combination he

open Classical in
private noncomputable def devicePointFilter (d h : P256Scalar) (reply : Option P256Point) :
    Option P256Point :=
  reply.bind fun K => if h = 0 ∨ signatureChordExceptional d h K then none else some K

/-- The `DeviceSignature` public point after one message representative. `none`
causes a retry with a newly salted message. The honest signer always has a
usable nonce, so its defensive missing-signature branch has zero mass. -/
noncomputable def deviceSignaturePointAttempt (d h : P256Scalar) : ProbComp (Option P256Point) :=
  devicePointFilter d h <$> signedNoncePoint d h

open Classical in
/-- The public ideal attempt keeps the representative-zero retry and uses no
secret key to generate the point. -/
noncomputable def idealDeviceSignaturePointAttempt (h : P256Scalar) : ProbComp (Option P256Point) :=
  if h = 0 then pure none else some <$> idealNoncePoint

/-- A fixed representative may be adversarially chosen. The `s = 0` signing
rejection and the full affine chord exception together affect at most two
reduced x-coordinate fibers. The exact zero-representative retry is shared. -/
theorem deviceSignaturePointAttempt_tv {d : P256Scalar} (hd : d ≠ 0) (h : P256Scalar) :
    letI : MeasurableSpace (Option P256Point) := ⊤
    measureETVDist (deviceSignaturePointAttempt d h) (idealDeviceSignaturePointAttempt h) ≤
      8 / ((p256Order - 5 : Nat) : ℝ≥0∞) := by
  classical
  let : MeasurableSpace (Option P256Point) := ⊤
  by_cases hh : h = 0
  · have he : deviceSignaturePointAttempt d h =ᵈ (pure none : ProbComp (Option P256Point)) := by
      unfold deviceSignaturePointAttempt
      have hf : devicePointFilter d h = (fun _ => none) := by
        funext x
        cases x <;> simp [devicePointFilter, hh]
      rw [hf]
      exact OracleComp.EvalDistEq.map_const _ _
    rw [idealDeviceSignaturePointAttempt, ite_eq_left hh, Socket.measureETVDist_congr he EvalDistEq.rfl,
      measureETVDist_self]
    exact zero_le
  unfold deviceSignaturePointAttempt idealDeviceSignaturePointAttempt
  rw [signedNoncePoint_eq hd, ite_eq_right hh, idealNoncePoint, Functor.map_map, Functor.map_map]
  let bad (k : ↥publicNonceScalars) :=
    p256XModOrder (k.val • p256Generator) = h / d ∨ p256XModOrder (k.val • p256Generator) = -h / d
  refine (uniformSubsetMap_le _ _ _ _ (usable_subset d h) _ _ bad ?_).trans ?_
  · intro k hgood
    refine ⟨usable_of_not_bad hd k (fun he => hgood (Or.inr he)), ?_⟩
    have hr := (Finset.mem_filter.mp k.property).2.2
    have he : ¬ signatureChordExceptional d h (k.val • p256Generator) :=
      fun he => hgood (signatureChordExceptional_fibers hd hh hr he)
    simp [devicePointFilter, hh, he]
  · refine (prEvent_or_le _ _ _).trans ?_
    calc
      _ ≤ 4 / ((p256Order - 5 : Nat) : ℝ≥0∞) + 4 / ((p256Order - 5 : Nat) : ℝ≥0∞) :=
        add_le_add (publicNonceScalars_prEvent_fiber _) (publicNonceScalars_prEvent_fiber _)
      _ = _ := by rw [← ENNReal.add_div]; norm_num

/-- The ideal sampler satisfies the two nonce-point checks read by the mode-1 verifier. -/
theorem idealNoncePoint_supported {K : P256Point} (hK : K ∈ support idealNoncePoint) :
    K ≠ 0 ∧ p256XModOrder K ≠ 0 := by
  rw [idealNoncePoint, support_map] at hK
  obtain ⟨k, _, rfl⟩ := hK
  obtain ⟨hn, hr⟩ := (Finset.mem_filter.mp k.property).2
  exact ⟨smul_ne_zero hn p256Generator_ne_zero, hr⟩

/-- A successful real attempt satisfies the verifier's three public signature
stage checks. The stronger chord condition comes from the honest prover. -/
theorem deviceSignaturePointAttempt_supported {d h : P256Scalar} (hd : d ≠ 0) {K : P256Point}
    (hK : some K ∈ support (deviceSignaturePointAttempt d h)) :
    K ≠ 0 ∧ h ≠ 0 ∧ p256XModOrder K ≠ 0 ∧ ¬ signatureChordExceptional d h K := by
  classical
  rw [deviceSignaturePointAttempt, signedNoncePoint_eq hd, Functor.map_map, support_map] at hK
  obtain ⟨k, _, hk⟩ := hK
  change (if h = 0 ∨ signatureChordExceptional d h (k.val • p256Generator) then none else
    some (k.val • p256Generator)) = some K at hk
  split at hk
  · cases hk
  · rename_i hgood
    obtain rfl := Option.some.inj hk
    have hu := usable_iff.mp k.property
    exact ⟨hu.2.1, fun hz => hgood (Or.inl hz), hu.2.2.1, fun he => hgood (Or.inr he)⟩

section ScalarMultiplication

/-- The nonce used in `SMCommit` excludes all three specified scalars. -/
noncomputable def smUsableOmega (zeta : P256Scalar) : Finset P256Scalar :=
  ((Finset.univ.erase 0).erase zeta).erase (2 * zeta)

private theorem eraseThree_nonempty {A : Type} [Fintype A] [DecidableEq A] (a b c : A)
    (hlarge : 3 < Fintype.card A) :
    (((Finset.univ.erase a).erase b).erase c).Nonempty := by
  have h0 := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset A)) (a := a)
  have h1 := Finset.pred_card_le_card_erase (s := (Finset.univ : Finset A).erase a) (a := b)
  have h2 := Finset.pred_card_le_card_erase (s := ((Finset.univ : Finset A).erase a).erase b) (a := c)
  rw [Finset.card_univ] at h0
  exact Finset.card_pos.mp (by omega)

private theorem smUsableOmega_nonempty (zeta : P256Scalar) : (smUsableOmega zeta).Nonempty := by
  apply eraseThree_nonempty
  rw [ZMod.card]
  decide

private def smAlpha (bit : Bool) (zeta omega : P256Scalar) : P256Scalar :=
  if bit then omega - zeta else omega

/-- The scalar chosen by `SMRespond` in the shared-bit profile's selected
branch. Every round has a fresh uniform draw from the exact usable set. -/
noncomputable def smResponseScalar (bit : Bool) (zeta : P256Scalar) : ProbComp P256Scalar :=
  (fun omega => smAlpha bit zeta omega.val) <$> draw (smUsableOmega zeta) (smUsableOmega_nonempty zeta)

/-- The nonce drawn in raw `SMCommit`, prior to the shared-bit challenge. -/
noncomputable def smDrawOmega (zeta : P256Scalar) : ProbComp P256Scalar :=
  Subtype.val <$> draw (smUsableOmega zeta) (smUsableOmega_nonempty zeta)

/-- The two response laws read their scalar from the same raw pre-challenge draw. -/
theorem smResponseScalar_eq_map (bit : Bool) (zeta : P256Scalar) :
    smResponseScalar bit zeta =
      (fun omega => if bit then omega - zeta else omega) <$> smDrawOmega zeta := by
  rw [smDrawOmega, Functor.map_map]
  rfl

private noncomputable def nonzeroScalars : Finset P256Scalar := Finset.univ.erase 0

private theorem eraseUniv_card {A : Type} [Fintype A] [DecidableEq A] (a : A) :
    (Finset.univ.erase a).card = Fintype.card A - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

private theorem p256EraseUniv_card (a : P256Scalar) : (Finset.univ.erase a).card = p256Order - 1 := by
  calc
    _ = Fintype.card P256Scalar - 1 := eraseUniv_card a
    _ = _ := congrArg (· - 1) (ZMod.card p256Order)

private theorem nonzeroScalars_card : nonzeroScalars.card = p256Order - 1 := p256EraseUniv_card 0

private theorem nonzeroScalars_nonempty : nonzeroScalars.Nonempty := by
  apply Finset.card_pos.mp
  rw [nonzeroScalars_card]
  decide

/-- The public reference scalar is uniform over the range admitted by the
scalar-multiplication response verifier. -/
noncomputable def idealSMResponseScalar : ProbComp P256Scalar :=
  Subtype.val <$> draw nonzeroScalars nonzeroScalars_nonempty

private noncomputable def smAlphaSpace (bit : Bool) (zeta : P256Scalar) : Finset P256Scalar :=
  Finset.univ.erase (if bit then zeta else 0)

private theorem smAlphaSpace_card (bit : Bool) (zeta : P256Scalar) :
    (smAlphaSpace bit zeta).card = p256Order - 1 := p256EraseUniv_card _

private theorem smAlphaSpace_nonempty (bit : Bool) (zeta : P256Scalar) : (smAlphaSpace bit zeta).Nonempty := by
  apply Finset.card_pos.mp
  rw [smAlphaSpace_card]
  decide

private theorem smAlpha_ne_zero_iff (bit : Bool) (zeta omega : P256Scalar) :
    smAlpha bit zeta omega ≠ 0 ↔ omega ∈ smAlphaSpace bit zeta := by
  cases bit <;> simp [smAlpha, smAlphaSpace, sub_eq_zero]

private theorem smAlpha_ideal (bit : Bool) (zeta : P256Scalar) :
    (fun omega : ↥(smAlphaSpace bit zeta) => smAlpha bit zeta omega.val) <$>
        draw (smAlphaSpace bit zeta) (smAlphaSpace_nonempty bit zeta) =ᵈ idealSMResponseScalar := by
  let : SampleableType ↥(smAlphaSpace bit zeta) :=
    SampleableType.finsetCoe _ (smAlphaSpace_nonempty bit zeta)
  let : SampleableType ↥nonzeroScalars := SampleableType.finsetCoe _ nonzeroScalars_nonempty
  let f (k : ↥(smAlphaSpace bit zeta)) : ↥nonzeroScalars :=
    ⟨smAlpha bit zeta k.val, Finset.mem_erase.mpr ⟨(smAlpha_ne_zero_iff bit zeta k.val).mpr k.property,
      Finset.mem_univ _⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b he
      have he := congrArg Subtype.val he
      change smAlpha bit zeta a.val = smAlpha bit zeta b.val at he
      apply Subtype.ext
      cases bit <;> simpa [smAlpha] using he
    · intro a
      let k : P256Scalar := if bit then a.val + zeta else a.val
      have he : smAlpha bit zeta k = a.val := by cases bit <;> simp [smAlpha, k]
      have hn := (Finset.mem_erase.mp a.property).1
      refine ⟨⟨k, (smAlpha_ne_zero_iff bit zeta k).mp (he ▸ hn)⟩, Subtype.ext he⟩
  have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective hf).map Subtype.val
  rw [Functor.map_map] at h
  exact h

/-- Releasing the exact scalar for either fixed shared-bit challenge incurs
at most `2/(n−1)` total variation. This marginal uses the actual three
exclusions and keeps the selected scalar's canonical representative. -/
theorem smResponseScalar_tv (bit : Bool) (zeta : P256Scalar) :
    letI : MeasurableSpace P256Scalar := ⊤
    measureETVDist (smResponseScalar bit zeta) idealSMResponseScalar ≤
      2 / ((p256Order - 1 : Nat) : ℝ≥0∞) := by
  classical
  let : MeasurableSpace P256Scalar := ⊤
  let B := smAlphaSpace bit zeta
  let U := smUsableOmega zeta
  let excluded : Finset P256Scalar := {if bit then 0 else zeta, 2 * zeta}
  have hs : U ⊆ B := by
    intro k hk
    simp only [U, smUsableOmega, Finset.mem_erase, Finset.mem_univ, and_true] at hk
    cases bit <;> simp_all [B, smAlphaSpace]
  rw [← Socket.measureETVDist_congr EvalDistEq.rfl (smAlpha_ideal bit zeta)]
  unfold smResponseScalar
  refine (uniformSubsetMap_le B U (smUsableOmega_nonempty zeta) (smAlphaSpace_nonempty bit zeta) hs
    (fun k => smAlpha bit zeta k.val) (fun k => smAlpha bit zeta k.val)
    (fun k => k.val ∈ excluded) ?_).trans ?_
  · intro k hk
    have hb := k.property
    have hmem : k.val ∈ U := by
      cases bit <;> simp_all [B, U, excluded, smAlphaSpace, smUsableOmega]
    exact ⟨hmem, rfl⟩
  · rw [prEvent_draw, smAlphaSpace_card]
    refine ENNReal.div_le_div_right ?_ _
    have hcard : (Finset.univ.filter (fun k : ↥B => k.val ∈ excluded)).card ≤ 2 := by
      refine (Finset.card_le_card_of_injOn Subtype.val (fun k hk => (Finset.mem_filter.mp hk).2)
        Subtype.val_injective.injOn).trans ?_
      simpa only [excluded, Finset.card_singleton] using
        Finset.card_insert_le (if bit then 0 else zeta) ({2 * zeta} : Finset P256Scalar)
    exact_mod_cast hcard

/-- Each real scalar passes the range and finite-opened-point checks shared
with `SMRoundVerify`, before checking the commitment and PA transcript. -/
theorem smResponseScalar_supported (bit : Bool) (zeta : P256Scalar) {K : P256Point} (hK : K ≠ 0)
    {alpha : P256Scalar} (ha : alpha ∈ support (smResponseScalar bit zeta)) :
    alpha.val ≠ 0 ∧ alpha.val < p256Order ∧ alpha • K ≠ 0 := by
  rw [smResponseScalar, support_map] at ha
  obtain ⟨w, _, rfl⟩ := ha
  have hw := w.property
  have hnonzero : smAlpha bit zeta w.val ≠ 0 := by
    cases bit <;> simp_all [smAlpha, smUsableOmega, sub_eq_zero]
  refine ⟨?_, (smAlpha bit zeta w.val).val_lt, smul_ne_zero hnonzero hK⟩
  exact fun hz => hnonzero (ZMod.val_injective p256Order (hz.trans (ZMod.val_zero).symm))

/-- The nonce corresponding to a revealed scalar in the fixed challenge branch. -/
def smOmegaFromResponse (bit : Bool) (zeta alpha : P256Scalar) : P256Scalar :=
  if bit then alpha + zeta else alpha

/-- The real scalar never comes from one of the three excluded nonces. -/
theorem smResponseScalar_omega {bit : Bool} {zeta alpha : P256Scalar}
    (ha : alpha ∈ support (smResponseScalar bit zeta)) : smOmegaFromResponse bit zeta alpha ∈ smUsableOmega zeta := by
  rw [smResponseScalar, support_map] at ha
  obtain ⟨w, _, rfl⟩ := ha
  cases bit <;> simp [smOmegaFromResponse, smAlpha]

/-- The public reference scalar has nonzero canonical value. -/
theorem idealSMResponseScalar_supported {alpha : P256Scalar} (ha : alpha ∈ support idealSMResponseScalar) :
    alpha ≠ 0 := by
  rw [idealSMResponseScalar, support_map] at ha
  obtain ⟨a, _, rfl⟩ := ha
  exact (Finset.mem_erase.mp a.property).1

end ScalarMultiplication
open Classical in
private noncomputable def devicePointScaleFilter (d h : P256Scalar) :
    Option (Signing.Signature P256Scalar) → Option (P256Point × P256Scalar)
  | none => none
  | some sig =>
    let K := Signing.verificationPoint p256Generator (d • p256Generator) h sig
    if h = 0 ∨ signatureChordExceptional d h K then none else some (K, sig.2 / sig.1)

/-- The same signature stage with the honest private `zeta = s/r` retained
for the later link and scalar-multiplication proof. -/
noncomputable def deviceSignatureAttemptWithScale (d h : P256Scalar) : ProbComp (Option (P256Point × P256Scalar)) :=
  devicePointScaleFilter d h <$> Signing.randomizedSign p256XModOrder p256Generator d h

/-- Removing the private witness gives exactly the existing public attempt. -/
theorem deviceSignatureAttemptWithScale_projection (d h : P256Scalar) :
    Option.map Prod.fst <$> deviceSignatureAttemptWithScale d h = deviceSignaturePointAttempt d h := by
  unfold deviceSignatureAttemptWithScale deviceSignaturePointAttempt signedNoncePoint
  simp only [Functor.map_map]
  congr 1
  funext sig
  cases sig with
  | none => rfl
  | some sig =>
    change (Option.map Prod.fst (devicePointScaleFilter d h (some sig))) =
      devicePointFilter d h (some (Signing.verificationPoint p256Generator (d • p256Generator) h sig))
    by_cases hz : h = 0 ∨ signatureChordExceptional d h
      (Signing.verificationPoint p256Generator (d • p256Generator) h sig)
    · simp [devicePointScaleFilter, devicePointFilter, hz]
    · simp [devicePointScaleFilter, devicePointFilter, hz]

private theorem randomizedSign_supported_valid {d h : P256Scalar} (hd : d ≠ 0)
    {sig : Signing.Signature P256Scalar}
    (hs : some sig ∈ support (Signing.randomizedSign p256XModOrder p256Generator d h)) :
    SignatureValid p256XModOrder p256Generator (d • p256Generator) h sig.1 sig.2 := by
  rw [Signing.randomizedSign, dite_eq_left (usable_nonempty hd), mem_support_bind_iff] at hs
  obtain ⟨u, _, hu⟩ := hs
  have he := Signing.signatureFromNonce_valid p256XModOrder p256Generator d h u.val (usable_iff.mp u.property)
  have hs : sig = Signing.signatureFromNonce p256XModOrder p256Generator d h u.val := by
    simpa only [support_pure, Set.mem_singleton_iff, Option.some.injEq] using hu
  subst sig
  exact he

/-- Every retained witness is the exact scalar of a valid honest signature.
The exceptional representative and chord checks are applied to that signature. -/
theorem deviceSignatureAttemptWithScale_supported {d h : P256Scalar} (hd : d ≠ 0)
    {K : P256Point} {zeta : P256Scalar}
    (ho : some (K, zeta) ∈ support (deviceSignatureAttemptWithScale d h)) :
    ∃ sig : Signing.Signature P256Scalar,
      SignatureValid p256XModOrder p256Generator (d • p256Generator) h sig.1 sig.2 ∧
      Signing.verificationPoint p256Generator (d • p256Generator) h sig = K ∧
      zeta = sig.2 / sig.1 ∧ h ≠ 0 ∧ ¬ signatureChordExceptional d h K := by
  classical
  rw [deviceSignatureAttemptWithScale, support_map] at ho
  obtain ⟨reply, hs, he⟩ := ho
  cases reply with
  | none => cases he
  | some sig =>
    let pt := Signing.verificationPoint p256Generator (d • p256Generator) h sig
    change (if h = 0 ∨ signatureChordExceptional d h pt then none else some (pt, sig.2 / sig.1)) =
      some (K, zeta) at he
    split at he
    · cases he
    · rename_i hgood
      have hsvalid := randomizedSign_supported_valid hd hs
      obtain ⟨heK, heZ⟩ := Prod.mk.inj (Option.some.inj he)
      exact ⟨sig, hsvalid, heK, heZ.symm, fun hzero => hgood (Or.inl hzero),
        fun hbad => hgood (Or.inr (heK.symm ▸ hbad))⟩

end DeviceBinding
