-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Tree1.Theorem
import Socket.TreeExtractor

/-!
# P6.1 (XT′) Collecting children on a table

`collectChildren` with randomized children, under VCV-io's counter on a table `T`:
* `collect_sound`: the children's challenges are distinct values of the pool, and every collected
  child has the children's soundness property;
* `collect_length`: with at least `r` values of the pool whose child always succeeds, `r`
  children are collected.
-/

open OracleComp OracleSpec Rewinding

namespace Socket

open Star

variable {Chal : Type} [DecidableEq Chal] {P : ℕ} {α W : Type} (T : (Fin P → Chal) → α)

omit [DecidableEq Chal] in
/-- A list is its `i`-th element and the rest, up to order. -/
theorem perm_getElem_eraseIdx {β : Type} (l : List β) (i : ℕ) (hi : i < l.length) :
    l.Perm (l[i] :: l.eraseIdx i) := by
  have h := List.perm_insertIdx (i := i) l[i] (l.eraseIdx i)
    (by rw [List.length_eraseIdx_of_lt hi]; omega)
  rwa [List.insertIdx_eraseIdx_getElem hi] at h

/-- The sampler of the extractor's collections. -/
noncomputable abbrev lsample (P : ℕ) (Chal α : Type) (n : ℕ) :
    OracleComp (LookupSpec P Chal α) (Fin (n + 1)) :=
  liftM (unifSpec.query n)

omit [DecidableEq Chal] in
/-- **The children's challenges are distinct values of the pool; every child is sound.** -/
theorem collect_sound (child : Chal → OracleComp (LookupSpec P Chal α) (Option (Chal × W)))
    (Q : Chal × W → Prop)
    (hchild : ∀ x s z, z ∈ support ((simulateQ (coins (S := ℕ) + counted T) (child x)).run s) →
      ∀ w, z.1 = some w → w.1 = x ∧ Q w) (n : ℕ) :
    ∀ (r : ℕ) (pool : List Chal), pool.length = n → pool.Nodup → ∀ s z,
      z ∈ support ((simulateQ (coins (S := ℕ) + counted T)
        (collectChildren (lsample P Chal α) child r pool)).run s) →
      (z.1.map Prod.fst).Nodup ∧ ∀ w ∈ z.1, w.1 ∈ pool ∧ Q w := by
  induction n with
  | zero =>
    intro r pool hp _ s z hz
    obtain rfl := List.length_eq_zero_iff.mp hp
    simp only [collectChildren_nil, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    simp
  | succ n ih =>
    intro r pool hp hnd s z hz
    cases r with
    | zero =>
      simp only [collectChildren_zero, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      simp
    | succ r =>
      cases pool with
      | nil => simp at hp
      | cons c cs =>
        rw [collectChildren_cons] at hz
        simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
        obtain ⟨⟨i, s1⟩, -, ⟨w?, s2⟩, hw, hz⟩ := hz
        have hi : (i : ℕ) < (c :: cs).length := by simpa using i.isLt
        have hlen : ((c :: cs).eraseIdx i).length = n := by
          rw [List.length_eraseIdx_of_lt hi]
          simp only [List.length_cons] at hp ⊢
          omega
        have hnd' : ((c :: cs).eraseIdx i).Nodup := hnd.sublist (List.eraseIdx_sublist _ _)
        cases w? with
        | none =>
          obtain ⟨h1, h2⟩ := ih _ _ hlen hnd' _ _ hz
          exact ⟨h1, fun w hw => ⟨List.mem_of_mem_eraseIdx (h2 w hw).1, (h2 w hw).2⟩⟩
        | some w =>
          simp only [simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hz
          obtain ⟨y, hy, rfl⟩ := hz
          obtain ⟨hk, hQ⟩ := hchild _ _ _ hw w rfl
          obtain ⟨hnd2, hall⟩ := ih _ _ hlen hnd' _ _ hy
          refine ⟨?_, fun v hv => ?_⟩
          · refine List.nodup_cons.mpr ⟨fun hmem => ?_, hnd2⟩
            obtain ⟨v, hv, hv1⟩ := List.mem_map.mp hmem
            have hvp := (hall v hv).1
            rw [hv1, hk] at hvp
            exact (List.nodup_cons.mp ((perm_getElem_eraseIdx _ _ hi).nodup_iff.mp hnd)).1 hvp
          · rcases List.mem_cons.mp hv with rfl | hv
            · exact ⟨hk ▸ List.getElem_mem hi, hQ⟩
            · exact ⟨List.mem_of_mem_eraseIdx (hall v hv).1, (hall v hv).2⟩

omit [DecidableEq Chal] in
/-- **Enough always-successful children give `r` children.** -/
theorem collect_length (child : Chal → OracleComp (LookupSpec P Chal α) (Option W))
    (G : Chal → Prop) [DecidablePred G]
    (hG : ∀ x, G x → ∀ s z, z ∈ support ((simulateQ (coins (S := ℕ) + counted T) (child x)).run s) →
      z.1.isSome) (n : ℕ) :
    ∀ (r : ℕ) (pool : List Chal), pool.length = n → r ≤ pool.countP (fun x => decide (G x)) →
      ∀ s z, z ∈ support ((simulateQ (coins (S := ℕ) + counted T)
        (collectChildren (lsample P Chal α) child r pool)).run s) → z.1.length = r := by
  induction n with
  | zero =>
    intro r pool hp hr s z hz
    obtain rfl := List.length_eq_zero_iff.mp hp
    simp only [List.countP_nil, Nat.le_zero] at hr
    subst hr
    simp only [collectChildren_nil, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz
    subst hz
    rfl
  | succ n ih =>
    intro r pool hp hr s z hz
    cases r with
    | zero =>
      simp only [collectChildren_zero, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      rfl
    | succ r =>
      cases pool with
      | nil => simp at hp
      | cons c cs =>
        rw [collectChildren_cons] at hz
        simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
        obtain ⟨⟨i, s1⟩, -, ⟨w?, s2⟩, hw, hz⟩ := hz
        have hi : (i : ℕ) < (c :: cs).length := by simpa using i.isLt
        have hlen : ((c :: cs).eraseIdx i).length = n := by
          rw [List.length_eraseIdx_of_lt hi]
          simp only [List.length_cons] at hp ⊢
          omega
        have hcnt := ((perm_getElem_eraseIdx _ _ hi).countP_eq (fun x => decide (G x))).trans
          List.countP_cons
        cases w? with
        | none =>
          have hx : ¬ G (c :: cs)[(i : ℕ)] := fun hg => by
            simpa using hG _ hg _ _ hw
          refine ih _ _ hlen ?_ _ _ hz
          simp only [hx, decide_false, Bool.false_eq_true, ite_false, add_zero] at hcnt
          omega
        | some w =>
          simp only [simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hz
          obtain ⟨y, hy, rfl⟩ := hz
          have := ih r _ hlen (by split_ifs at hcnt <;> omega) _ _ hy
          simp [this]

end Socket
