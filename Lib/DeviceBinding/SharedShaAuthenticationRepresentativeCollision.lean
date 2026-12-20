-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.InnerDigestSigning
import DeviceBinding.SharedShaAuthenticationSchedule

/-! # Representative aliases in the ordinary public SHA game -/

namespace DeviceBinding.SharedShaReplay

open OracleComp OracleSpec ENNReal SharedShaXmd

set_option exponentiation.threshold 1024
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

private abbrev p256Representative := InnerDigestSigning.p256Representative

private theorem ennreal_nat_mono {a b : Nat} (h : a ≤ b) : (a : ℝ≥0∞) ≤ b := by exact_mod_cast h

private theorem representative_lifts (digest : BindingDigest) (representative : P256Scalar)
    (h : p256Representative digest = representative) :
    digest.val = representative.val ∨ digest.val = representative.val + p256Order := by
  have hr : digest.val % p256Order = representative.val := by
    rw [← InnerDigestSigning.p256Representative_val]
    exact congrArg ZMod.val h
  have upper : digest.val / p256Order < 2 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < p256Order)).2
      (digest.isLt.trans_le (by decide : 2 ^ 256 ≤ p256Order * 2))
  have split : digest.val / p256Order = 0 ∨ digest.val / p256Order = 1 := by
    generalize hd : digest.val / p256Order = quotient at upper ⊢
    omega
  have decomposed := Nat.mod_add_div digest.val p256Order
  rw [hr] at decomposed
  rcases split with quotient | quotient
  · exact Or.inl (by simpa only [quotient, mul_zero, Nat.add_zero] using decomposed.symm)
  · exact Or.inr (by simpa only [quotient, mul_one] using decomposed.symm)

/-- Every P-256 representative has at most two 256-bit preimages. -/
theorem representative_fibre_le_two (representative : P256Scalar) :
    (Finset.univ.filter (fun digest : BindingDigest => p256Representative digest = representative)).card ≤ 2 := by
  let fibre := Finset.univ.filter (fun digest : BindingDigest => p256Representative digest = representative)
  have hinj : Function.Injective (Fin.val : BindingDigest → Nat) := fun _ _ h => Fin.ext h
  rw [← Finset.card_image_of_injective fibre hinj]
  have sub : fibre.image Fin.val ⊆ {representative.val, representative.val + p256Order} := by
    intro number h
    obtain ⟨digest, hd, rfl⟩ := Finset.mem_image.mp h
    have he := (Finset.mem_filter.mp hd).2
    simpa only [Finset.mem_insert, Finset.mem_singleton] using representative_lifts digest representative he
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)

theorem freshRepresentative_point_le (representative : P256Scalar) :
    Pr{let digest ← $ᵗ BindingDigest}[p256Representative digest = representative] ≤
      2 * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  rw [SampleableType.prEvent_uniformSample]
  have hc : Fintype.card BindingDigest = 2 ^ 256 := Fintype.card_fin _
  rw [hc, div_eq_mul_inv]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul' (ennreal_nat_mono (representative_fibre_le_two representative)) le_rfl

private theorem runPublic_miss (table : Cache) (key : ByteArray) (fresh : table key = none) :
    runPublic (raw key) table =
      (fun digest => (digest, Function.update table key (some digest))) <$> ($ᵗ BindingDigest) := by
  simp only [runPublic, raw, simulateQ_spec_query, Signing.Table.impl, StateT.run, fresh]
  rfl

/-- An unseen byte address in the ordinary raw SHA game has at most
two digest preimages per previously cached representative. The finite
cover can include earlier adaptive raw, signer or XMD reads. -/
theorem freshSha_representative_alias_le (table : Cache) (keys : Finset ByteArray)
    (covered : Covers keys table) (key : ByteArray) (fresh : table key = none) :
    Pr{let z ← runPublic (raw key) table}[
      ∃ oldKey digest, table oldKey = some digest ∧ p256Representative digest = p256Representative z.1] ≤
        2 * (keys.card : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  let known := keys.image (fun address => (table address).map p256Representative)
  have card : known.card ≤ keys.card := Finset.card_image_le
  rw [runPublic_miss table key fresh, prEvent_map]
  refine (prEvent_mono _ _ (fun candidate => some (p256Representative candidate) ∈ known) (fun d hd => ?_)).trans ?_
  · obtain ⟨address, previous, present, sameRep⟩ := hd
    refine Finset.mem_image.mpr ⟨address, covered address (by rw [present]; simp), ?_⟩
    simp only [present, Option.map_some, sameRep]
  · have point (r : Option P256Scalar) :
        Pr{let digest ← $ᵗ BindingDigest}[some (p256Representative digest) = r] ≤
          2 * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
      cases r with
      | none => simp
      | some representative => simpa only [Option.some.injEq] using freshRepresentative_point_le representative
    have hits := prEvent_hits_finset ($ᵗ BindingDigest) (some ∘ p256Representative) known _ point
    have bound : (known.card : ℝ≥0∞) ≤ keys.card := ennreal_nat_mono card
    exact hits.trans (by rw [← mul_assoc, mul_comm 2 (keys.card : ℝ≥0∞)]; gcongr)

/-- A collision concerns two distinct byte addresses whose digest reductions
give the same representative. Repeated reads of one address are excluded. -/
def RepresentativeCacheCollision (table : Cache) : Prop :=
  ∃ x y dx dy, x ≠ y ∧ table x = some dx ∧ table y = some dy ∧
    p256Representative dx = p256Representative dy

private theorem updateCollision_prior (table : Cache) (key : ByteArray) (d : BindingDigest)
    (clean : ¬ RepresentativeCacheCollision table)
    (collision : RepresentativeCacheCollision (Function.update table key (some d))) :
    ∃ oldKey prior, table oldKey = some prior ∧ p256Representative prior = p256Representative d := by
  obtain ⟨x, y, dx, dy, different, hx, hy, same⟩ := collision
  by_cases first : x = key
  · subst x
    rw [Function.update_self] at hx
    rw [Function.update_of_ne different.symm] at hy
    exact ⟨y, dy, hy, same.symm.trans (congrArg p256Representative (Option.some.inj hx)).symm⟩
  by_cases second : y = key
  · subst y
    rw [Function.update_self] at hy
    rw [Function.update_of_ne first] at hx
    exact ⟨x, dx, hx, same.trans (congrArg p256Representative (Option.some.inj hy)).symm⟩
  rw [Function.update_of_ne first] at hx
  rw [Function.update_of_ne second] at hy
  exact (clean ⟨x, y, dx, dy, different, hx, hy, same⟩).elim

/-- Bound previously unseen raw addresses along every continuation. Existing
addresses and private coins use none of the remaining budget. -/
def DistinctShaBudget {A : Type} (P : OracleComp Raw A) : Nat → Finset ByteArray → Prop :=
  OracleComp.recOn (motive := fun _ => Nat → Finset ByteArray → Prop) P (fun _ _ _ => True)
    fun t _ next q seen => match t with
      | .inl _ => ∀ coin, next coin q seen
      | .inr key =>
        if key ∈ seen then ∀ word, next word q seen
        else 0 < q ∧ ∀ word, next word (q - 1) (insert key seen)

theorem distinctShaBudget_of_rawCount {A : Type} (P : OracleComp Raw A)
    (q : Nat) (hq : IsQueryBoundP P rawShaQuery q) (seen : Finset ByteArray) :
    DistinctShaBudget P q seen := by
  induction P using OracleComp.inductionOn generalizing q seen with
  | pure _ => trivial
  | query_bind t next ih =>
      rw [isQueryBoundP_query_bind_iff] at hq
      cases t with
      | inl n =>
          change ∀ x, DistinctShaBudget (next x) q seen
          intro coin
          exact ih coin q (hq.2 coin) seen
      | inr key =>
          change (if key ∈ seen then ∀ word, DistinctShaBudget (next word) q seen
            else 0 < q ∧ ∀ word, DistinctShaBudget (next word) (q - 1) (insert key seen))
          split
          · intro word
            exact ih word q ((hq.2 word).mono (Nat.sub_le q 1)) seen
          · exact ⟨hq.1.resolve_left (by simp [rawShaQuery]), fun word =>
              ih word (q - 1) (hq.2 word) (insert key seen)⟩

private noncomputable def representativePointMass : ℝ≥0∞ := 2 * (2 ^ 256 : ℝ≥0∞)⁻¹

private noncomputable def representativeBirthdayLoss (q seen : Nat) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range q, ((seen + j : Nat) : ℝ≥0∞) * representativePointMass

private theorem representativeBirthdayLoss_succ (q seen : Nat) :
    representativeBirthdayLoss (q + 1) seen =
      (seen : ℝ≥0∞) * representativePointMass + representativeBirthdayLoss q (seen + 1) := by
  simp only [representativeBirthdayLoss, Finset.sum_range_succ', Nat.add_zero]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by
    rw [← Nat.add_assoc, show seen + j + 1 = seen + 1 + j by omega]

private theorem rawRun_bind {A B : Type} (P : OracleComp Raw A)
    (next : A → OracleComp Raw B) (table : Cache) :
    runPublic (P >>= next) table = runPublic P table >>= fun z => runPublic (next z.1) z.2 := by
  simp only [runPublic, simulateQ_bind, StateT.run_bind]

private theorem runPublic_hit (table : Cache) (key : ByteArray) (digest : BindingDigest)
    (hit : table key = some digest) : runPublic (raw key) table = pure (digest, table) := by
  simp [runPublic, raw, Signing.Table.impl, StateT.run, hit]

private theorem representative_collision_from {A : Type} (P : OracleComp Raw A) (q : Nat)
    (table : Cache) (seen : Finset ByteArray) (hq : DistinctShaBudget P q seen)
    (known : ∀ key, table key ≠ none ↔ key ∈ seen) (clean : ¬ RepresentativeCacheCollision table) :
    Pr{let z ← runPublic P table}[RepresentativeCacheCollision z.2] ≤
      representativeBirthdayLoss q seen.card := by
  induction P using OracleComp.inductionOn generalizing q table seen with
  | pure output =>
      simp [runPublic, clean]
  | query_bind t next ih =>
      cases t with
      | inl n =>
          change ∀ coin, DistinctShaBudget (next coin) q seen at hq
          rw [rawRun_bind]
          have hc : runPublic (Raw.query (.inl n) : OracleComp Raw (Fin (n + 1))) table =
              (fun coin => (coin, table)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := rfl
          rw [hc, bind_map_left]
          apply prEvent_bind_le_of_forall_le
          intro coin
          exact ih coin q table seen (hq coin) known clean
      | inr key =>
          change (if key ∈ seen then ∀ word, DistinctShaBudget (next word) q seen
            else 0 < q ∧ ∀ word, DistinctShaBudget (next word) (q - 1) (insert key seen)) at hq
          change Pr{let z ← runPublic (raw key >>= next) table}[RepresentativeCacheCollision z.2] ≤ _
          rw [rawRun_bind]
          cases hread : table key with
          | some digest =>
              have hit : key ∈ seen := (known key).mp (by simp [hread])
              rw [ite_eq_left hit] at hq
              rw [runPublic_hit table key digest hread, pure_bind]
              exact ih digest q table seen (hq digest) known clean
          | none =>
              have miss : key ∉ seen := fun h => ((known key).mpr h) hread
              rw [ite_eq_right miss] at hq
              obtain ⟨positive, remainder⟩ := hq
              rw [runPublic_miss table key hread, bind_map_left]
              let write := fun d : BindingDigest => Function.update table key (some d)
              have before : Pr{let d ← $ᵗ BindingDigest}[RepresentativeCacheCollision (write d)] ≤
                  (seen.card : ℝ≥0∞) * representativePointMass := by
                have hf := freshSha_representative_alias_le table seen (fun k => (known k).mp) key hread
                rw [runPublic_miss table key hread, prEvent_map] at hf
                refine (prEvent_mono _ _ _ (updateCollision_prior table key · clean)).trans ?_
                simpa only [representativePointMass, ← mul_assoc, mul_comm 2 (seen.card : ℝ≥0∞)] using hf
              have after (d : BindingDigest) (_ : d ∈ support ($ᵗ BindingDigest))
                  (hf : ¬ RepresentativeCacheCollision (write d)) :
                  Pr{let z ← runPublic (next d) (write d)}[RepresentativeCacheCollision z.2] ≤
                    representativeBirthdayLoss (q - 1) (seen.card + 1) := by
                have knowMore (key' : ByteArray) : write d key' ≠ none ↔ key' ∈ insert key seen := by
                  by_cases eq : key' = key
                  · subst key'
                    simp [write]
                  · simp only [write, Function.update_of_ne eq, Finset.mem_insert, eq, false_or]
                    exact known key'
                rw [← Finset.card_insert_of_notMem miss]
                exact ih d (q - 1) (write d) (insert key seen) (remainder d) knowMore hf
              have step := prEvent_bind_le_prEvent_add_of_support _ _
                (fun d => RepresentativeCacheCollision (write d)) _ after
              refine step.trans ((add_le_add before le_rfl).trans_eq ?_)
              rw [← representativeBirthdayLoss_succ]
              congr 1
              omega

/-- In the ordinary shared SHA execution, q distinct byte addresses
produce a P-256 representative collision with probability at most the
triangular sum times the maximum mass of one representative. -/
theorem ordinarySha_representative_birthday {A : Type} (P : OracleComp Raw A) (q : Nat)
    (hq : DistinctShaBudget P q ∅) :
    Pr{let z ← runPublic P (fun _ => none)}[RepresentativeCacheCollision z.2] ≤
      ((q * (q - 1) / 2 : Nat) : ℝ≥0∞) * (2 * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
  have h := representative_collision_from P q (fun _ => none) ∅ hq (by simp)
    (by rintro ⟨_, _, _, _, _, hit, _, _⟩; cases hit)
  simp only [Finset.card_empty, representativeBirthdayLoss, Nat.zero_add] at h
  rw [← Finset.sum_mul, ← Nat.cast_sum, Finset.sum_range_id] at h
  exact h

/-- A single pre-registered SHA cell is collision-free. Each fresh public
query can collide with that cell as well as with the other fresh replies. -/
theorem ordinarySha_representative_birthday_from_one {A : Type} (P : OracleComp Raw A)
    (q : Nat) (address : ByteArray) (digest : BindingDigest)
    (hq : DistinctShaBudget P q {address}) :
    Pr{let z ← runPublic P (Function.update (fun _ => none) address (some digest))}[
      RepresentativeCacheCollision z.2] ≤
      ((q * (q + 1) / 2 : Nat) : ℝ≥0∞) * (2 * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
  let initial : Cache := Function.update (fun _ => none) address (some digest)
  have known (k : ByteArray) : initial k ≠ none ↔ k ∈ ({address} : Finset ByteArray) := by
    by_cases h : k = address
    · subst k
      simp [initial]
    · simp [initial, h]
  have clean : ¬ RepresentativeCacheCollision initial := by
    rintro ⟨left, right, u, v, distinct, hl, hr, _⟩
    have leftEq : left = address := Finset.mem_singleton.mp ((known _).mp (by simp [hl]))
    have rightEq : right = address := Finset.mem_singleton.mp ((known _).mp (by simp [hr]))
    exact distinct (leftEq.trans rightEq.symm)
  have h := representative_collision_from P q initial {address} hq known clean
  simp only [Finset.card_singleton, representativeBirthdayLoss] at h
  rw [← Finset.sum_mul, ← Nat.cast_sum] at h
  have triangular : (∑ j ∈ Finset.range q, (1 + j)) = q * (q + 1) / 2 := by
    have split := (Finset.sum_range_succ' (fun j : Nat => j) q).symm
    simpa [Nat.add_comm, Finset.sum_range_id, Nat.mul_comm] using split
  rw [triangular] at h
  exact h

end DeviceBinding.SharedShaReplay
