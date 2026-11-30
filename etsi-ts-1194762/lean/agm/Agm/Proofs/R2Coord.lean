-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.R2Inv
import Agm.Proofs.R2Psum
import Agm.Proofs.R2Poly

/-!
# P5.12 R2's algebra: the translation's coordinates

With well-formed issuer parameters, `B(m)`'s row is `0` at `g`'s coordinate and at the
hash-to-curve slots, and `1` at `P1`'s slot (`issuerB_none`, `issuerB_high`, `issuerB_P1`, in
`R2Psum.lean`). The added rows at `P1`'s slot sum to `Σ_j v_{A_j}/(x + e_j)` (`psum_items_P1`); with the issued
coefficients zero they vanish at `none` and off the hash-to-curve slots, and give the coefficient
at a slot (`psum_items_none`, `psum_items_off`, `psum_items_slot`). `keyrec_alg`: a relation
whose translation vanishes, with distinct issued `e`, has the key among the roots of `keyPoly`
(otherwise all its coefficients would vanish).
-/

namespace Agm.Bbs

variable {F : Type} [Field F] {n0 : ℕ} {ip : IssuerParams F}

omit [Field F] in
theorem mem_issuedFrom (p : ℕ) (items : List (Item F)) (q : ℕ × F) (hq : q ∈ issuedFrom p items) :
    ∃ msgs, Item.iss msgs q.2 ∈ items := by
  induction items generalizing p with
  | nil => simp [issuedFrom] at hq
  | cons a rest ih =>
      cases a with
      | h2c s =>
          obtain ⟨msgs, h⟩ := ih (p + 1) hq
          exact ⟨msgs, List.mem_cons_of_mem _ h⟩
      | iss msgs e =>
          simp only [issuedFrom, List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact ⟨msgs, List.mem_cons_self⟩
          · obtain ⟨msgs', h⟩ := ih (p + 1) hq
            exact ⟨msgs', List.mem_cons_of_mem _ h⟩

omit [Field F] in
theorem issuedFrom_getElem (p : ℕ) (items : List (Item F)) (j : ℕ) (hj : j < items.length)
    (msgs : List F) (e : F) (h : items[j] = .iss msgs e) : (p + j, e) ∈ issuedFrom p items := by
  induction items generalizing p j with
  | nil => simp at hj
  | cons a rest ih =>
      cases j with
      | zero =>
          simp only [List.getElem_cons_zero] at h
          subst h
          simp [issuedFrom]
      | succ j =>
          simp only [List.getElem_cons_succ] at h
          have := ih (p + 1) j (by simpa using hj) h
          cases a <;> simp only [issuedFrom, List.mem_cons] <;>
            first | exact (by rw [show p + (j + 1) = p + 1 + j by omega]; exact this)
                  | exact Or.inr (by rw [show p + (j + 1) = p + 1 + j by omega]; exact this)

omit [Field F] in
theorem mem_h2cSlots (items : List (Item F)) (s : ℕ) (h : Item.h2c s ∈ items) :
    s ∈ h2cSlots items := by
  induction items with
  | nil => simp at h
  | cons a rest ih =>
      rcases List.mem_cons.mp h with rfl | h'
      · simp [h2cSlots]
      · have := ih h'
        cases a <;> simp [h2cSlots, this]

variable (x : F) (nh : ℕ)

/-- The `P1`-coordinate of the added rows. -/
theorem psum_items_P1 (hwf : ip.WF n0) (i : Fin (n0 + nh)) (hi : i.val + 1 = ip.iP1)
    (v : List F) : ∀ (p : ℕ) (items : List (Item F)), (∀ s ∈ h2cSlots items, n0 ≤ s) →
      psum p v (items.map (itemRow ip x n0 nh)) (some i) =
        ((issuedFrom p items).map fun q => v.getD q.1 0 * (x + q.2)⁻¹).sum
  | _, [], _ => by simp [psum, issuedFrom]
  | p, .h2c s :: rest, hs => by
      have h1 := hs s (by simp [h2cSlots])
      have h2 : i.val < n0 := by have := (hwf.2 ip.iP1 (by simp)).2; omega
      simp only [List.map_cons, psum, Pi.add_apply, Pi.smul_apply, itemRow, unitRow, issuedFrom,
        smul_eq_mul, show i.val ≠ s by omega, ite_false, mul_zero, zero_add]
      exact psum_items_P1 hwf i hi v (p + 1) rest fun s' h' => hs s' (by simp [h2cSlots, h'])
  | p, .iss msgs e :: rest, hs => by
      simp only [List.map_cons, psum, Pi.add_apply, Pi.smul_apply, itemRow, issuedFrom,
        smul_eq_mul, issuerB_P1 hwf msgs i hi, mul_one, List.sum_cons]
      rw [psum_items_P1 hwf i hi v (p + 1) rest fun s' h' => hs s' (by simpa [h2cSlots] using h')]

/-- With the issued coefficients zero, the added rows vanish at `none`. -/
theorem psum_items_none (v : List F) : ∀ (p : ℕ) (items : List (Item F)),
    (∀ q ∈ issuedFrom p items, v.getD q.1 0 = 0) →
      psum p v (items.map (itemRow ip x n0 nh)) none = 0
  | _, [], _ => by simp [psum]
  | p, .h2c s :: rest, hz => by
      simp only [List.map_cons, psum, Pi.add_apply, Pi.smul_apply, itemRow, unitRow, smul_zero,
        zero_add]
      exact psum_items_none v (p + 1) rest hz
  | p, .iss msgs e :: rest, hz => by
      have h0 : v.getD p 0 = 0 := hz (p, e) (by simp [issuedFrom])
      simp only [List.map_cons, psum, Pi.add_apply, h0, zero_smul, Pi.zero_apply, zero_add]
      exact psum_items_none v (p + 1) rest fun q hq => hz q (by simp [issuedFrom, hq])

/-- With the issued coefficients zero, the added rows vanish at a slot that is no hash-to-curve
slot. -/
theorem psum_items_off (v : List F) (i : Fin (n0 + nh)) : ∀ (p : ℕ) (items : List (Item F)),
    (∀ q ∈ issuedFrom p items, v.getD q.1 0 = 0) → i.val ∉ h2cSlots items →
      psum p v (items.map (itemRow ip x n0 nh)) (some i) = 0
  | _, [], _, _ => by simp [psum]
  | p, .h2c s :: rest, hz, hi => by
      simp only [h2cSlots, List.mem_cons, not_or] at hi
      simp only [List.map_cons, psum, Pi.add_apply, Pi.smul_apply, itemRow, unitRow, hi.1,
        ite_false, smul_zero, zero_add]
      exact psum_items_off v i (p + 1) rest hz hi.2
  | p, .iss msgs e :: rest, hz, hi => by
      have h0 : v.getD p 0 = 0 := hz (p, e) (by simp [issuedFrom])
      simp only [List.map_cons, psum, Pi.add_apply, h0, zero_smul, Pi.zero_apply, zero_add]
      exact psum_items_off v i (p + 1) rest (fun q hq => hz q (by simp [issuedFrom, hq]))
        (by simpa [h2cSlots] using hi)

/-- With the issued coefficients zero and distinct slots, the added rows at the slot of the
`j`-th element (a hash-to-curve answer) give its coefficient. -/
theorem psum_items_slot (v : List F) (i : Fin (n0 + nh)) : ∀ (p : ℕ) (items : List (Item F)),
    (∀ q ∈ issuedFrom p items, v.getD q.1 0 = 0) → (h2cSlots items).Nodup →
      ∀ j (hj : j < items.length), items[j] = .h2c i.val →
        psum p v (items.map (itemRow ip x n0 nh)) (some i) = v.getD (p + j) 0
  | _, [], _, _, j, hj, _ => by simp at hj
  | p, .h2c s :: rest, hz, hnd, j, hj, hit => by
      simp only [h2cSlots, List.nodup_cons] at hnd
      cases j with
      | zero =>
          simp only [List.getElem_cons_zero, Item.h2c.injEq] at hit
          subst hit
          simp only [List.map_cons, psum, Pi.add_apply, Pi.smul_apply, itemRow, unitRow, ite_true,
            smul_eq_mul, mul_one, Nat.add_zero]
          rw [psum_items_off x nh v i (p + 1) rest hz hnd.1, add_zero]
      | succ j =>
          simp only [List.getElem_cons_succ] at hit
          have hmem : i.val ∈ h2cSlots rest := by
            have := List.getElem_mem (l := rest) (n := j) (by simpa using hj)
            rw [hit] at this
            exact mem_h2cSlots rest i.val this
          have hs : i.val ≠ s := fun e => hnd.1 (e ▸ hmem)
          simp only [List.map_cons, psum, Pi.add_apply, Pi.smul_apply, itemRow, unitRow, hs,
            ite_false, smul_zero, zero_add]
          rw [psum_items_slot v i (p + 1) rest hz hnd.2 j (by simpa using hj) hit]
          congr 1; omega
  | p, .iss msgs e :: rest, hz, hnd, j, hj, hit => by
      have h0 : v.getD p 0 = 0 := hz (p, e) (by simp [issuedFrom])
      cases j with
      | zero => simp at hit
      | succ j =>
          simp only [List.getElem_cons_succ] at hit
          simp only [List.map_cons, psum, Pi.add_apply, h0, zero_smul, Pi.zero_apply, zero_add]
          rw [psum_items_slot v i (p + 1) rest (fun q hq => hz q (by simp [issuedFrom, hq]))
            (by simpa [h2cSlots] using hnd) j (by simpa using hj) hit]
          congr 1; omega

/-- **R2's algebra**: a relation whose translation vanishes, with distinct issued `e`, has the key
among the roots of `keyPoly`. -/
theorem keyrec_alg [DecidableEq F] (hwf : ip.WF n0) (items : List (Item F))
    (hslots : ∀ s ∈ h2cSlots items, n0 ≤ s ∧ s < n0 + nh) (hnd : (h2cSlots items).Nodup)
    (hok : ∀ msgs e, Item.iss msgs e ∈ items → x + e ≠ 0)
    (hd : ((issuedFrom (1 + n0) items).map Prod.snd).Nodup)
    (v : List F) (hlen : v.length ≤ 1 + n0 + items.length) (hnz : ∃ a ∈ v, a ≠ 0)
    (hτ : translate v (rows0 n0 nh ++ items.map (itemRow ip x n0 nh)) = 0) :
    x ∈ (keyPoly ip.iP1 v (issuedFrom (1 + n0) items)).roots.toFinset := by
  rw [translate_eq_psum, psum_append] at hτ
  have hlen0 : (rows0 n0 nh : List (Option (Fin (n0 + nh)) → F)).length = 1 + n0 := by
    simp [rows0]; omega
  rw [hlen0, Nat.zero_add] at hτ
  have coord : ∀ o, psum 0 v (rows0 n0 nh) o +
      psum (1 + n0) v (items.map (itemRow ip x n0 nh)) o = 0 := fun o => by
    simpa using congrFun hτ o
  have r0none : psum 0 v (rows0 n0 nh) none = v.getD 0 0 := by
    simp [rows0, psum, gRow, psum_units_none]
  have r0some : ∀ i : Fin (n0 + nh), psum 0 v (rows0 n0 nh) (some i) =
      if i.val < n0 then v.getD (1 + i.val) 0 else 0 := by
    intro i
    simp [rows0, psum, gRow, psum_units_some]
  have hP1 : 1 ≤ ip.iP1 ∧ ip.iP1 ≤ n0 := hwf.2 ip.iP1 (by simp)
  let i₁ : Fin (n0 + nh) := ⟨ip.iP1 - 1, by omega⟩
  have hS := coord (some i₁)
  rw [r0some, ite_eq_left (show i₁.val < n0 by simp [i₁]; omega),
    psum_items_P1 x nh hwf i₁ (by simp [i₁]; omega) v (1 + n0) items
      (fun s hs => (hslots s hs).1)] at hS
  have hv1 : v.getD (1 + i₁.val) 0 = v.getD ip.iP1 0 := by
    simp only [i₁]; congr 1; omega
  rw [hv1] at hS
  refine mem_roots_keyPoly ip.iP1 v _ x hd (fun q hq => ?_) hS ?_
  · obtain ⟨msgs, hm⟩ := mem_issuedFrom _ _ q hq
    exact hok msgs q.2 hm
  · by_contra hall
    push Not at hall
    obtain ⟨-, h2⟩ := hall
    have hzero : ∀ k, k < 1 + n0 + items.length → v.getD k 0 = 0 := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        have := coord none
        rwa [r0none, psum_items_none x nh v (1 + n0) items h2, add_zero] at this
      by_cases hkg : k < 1 + n0
      · let i : Fin (n0 + nh) := ⟨k - 1, by omega⟩
        have := coord (some i)
        rw [r0some, ite_eq_left (show i.val < n0 by simp [i]; omega),
          psum_items_off x nh v i (1 + n0) items h2 (fun hm => by
            have := (hslots _ hm).1; simp [i] at this; omega), add_zero] at this
        simpa [i, show 1 + (k - 1) = k by omega] using this
      · obtain ⟨j, rfl⟩ : ∃ j, k = 1 + n0 + j := ⟨k - (1 + n0), by omega⟩
        have hj : j < items.length := by omega
        cases hit : items[j] with
        | iss msgs e => exact h2 _ (issuedFrom_getElem (1 + n0) items j hj msgs e hit)
        | h2c s =>
            have hs := hslots s (mem_h2cSlots items s (hit ▸ List.getElem_mem hj))
            let i : Fin (n0 + nh) := ⟨s, hs.2⟩
            have := coord (some i)
            rw [r0some, ite_eq_right (show ¬ i.val < n0 by simp [i]; omega), zero_add,
              psum_items_slot x nh v i (1 + n0) items h2 hnd j hj hit] at this
            exact this
    obtain ⟨a, ha, hane⟩ := hnz
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    exact hane (by rw [← getD_lt _ _ _ hk]; exact hzero k (by omega))

end Agm.Bbs
