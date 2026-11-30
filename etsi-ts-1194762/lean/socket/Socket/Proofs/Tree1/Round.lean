-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Tree1.Greedy

/-!
# P4.3 (XT₁) One proof's round on a table

Against a table `T` with VCV-io's counter, a proof's round at its entry `i` and position `j`
(`troundAt_counted`) is a `drawUntil` of `need` good values over `pool (c j)` (Theorem A's
`goodX`), then the greedy selection. Its consequences:
* `troundAt_sound`: a selected pair `(x, a)` has `x ≠ c j`, `a = T (update c j x)` and the proof
  good at `j` with `x`; the selection is valid (`greedySel_valid`);
* `troundAt_isSome_of_le`: the round succeeds when the pool holds `need` good values, given the
  slot's bound (`greedySel_length_eq`);
* `expectedCalls_troundAt_le`: at most `need · N / (good values in the pool + 1)` draws.
-/

open OracleComp OracleSpec Rewinding ENNReal

namespace Socket

open Star

variable {M : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
variable [DecidableEq Chal] [Fintype Chal] {P : ℕ} {α : Type}
  (T : (Fin P → Chal) → α) (idx : Fin M → α → Option (Fin P)) (ver : Fin M → α → Chal → Bool)

/-- The selection of a round from its draws. -/
def selOf (lp : LayoutProof M Chal Out) (i : Fin M) (c : Fin P → Chal) (j : Fin P)
    (d : List Chal) : Option (List (Chal × α)) :=
  let sel := greedySel lp.compat0 (c j) lp.sib [] (d.filterMap (witness T idx ver i c j))
  if sel.length = lp.sib then some sel else none

/-- **The counted law of a round** at entry `i` and position `j`. -/
theorem troundAt_counted (lp : LayoutProof M Chal Out) (c : Fin P → Chal) (b : α) (i : Fin M)
    (j : Fin P) (hi : lp.entry? = some i) (hj : idx i b = some j) (n : ℕ) :
    (simulateQ (coins (S := ℕ) + counted T) (troundAt idx ver c b lp)).run n =
      (fun d => (selOf T idx ver lp i c j d, n + d.length)) <$>
        ProbComp.drawUntil (goodX T idx ver i c j) lp.need (pool (c j)) := by
  have hchild : child idx ver i c j = keyChild (fun x => Function.update c j x)
      (fun x a => if idx i a = some j ∧ ver i a x = true then some (x, a) else none) := rfl
  unfold troundAt
  rw [hi]
  simp only [hj]
  rw [simulateQ_bind, StateT.run_bind, hchild,
    collectChildren_counted_table T _ _ (pool (c j)).length lp.need _ rfl n, bind_map_left]
  simp only [simulateQ_pure, StateT.run_pure, map_eq_bind_pure_comp, Function.comp_def]
  rfl

omit [DecidableEq Chal] [Fintype Chal] in
theorem mem_witness {i : Fin M} {c : Fin P → Chal} {j : Fin P} {d : List Chal}
    {y : Chal × α} (hy : y ∈ d.filterMap (witness T idx ver i c j)) :
    y.1 ∈ d ∧ y.2 = T (Function.update c j y.1) ∧ idx i y.2 = some j ∧ ver i y.2 y.1 = true := by
  obtain ⟨x, hx, hw⟩ := List.mem_filterMap.mp hy
  unfold witness at hw
  split_ifs at hw with hg
  cases hw
  exact ⟨hx, rfl, hg.1, hg.2⟩

omit [DecidableEq Chal] [Fintype Chal] in
theorem map_fst_filterMap_witness (i : Fin M) (c : Fin P → Chal) (j : Fin P) (d : List Chal) :
    (d.filterMap (witness T idx ver i c j)).map Prod.fst =
      d.filter (goodX T idx ver i c j) := by
  induction d with
  | nil => rfl
  | cons x d ih =>
    simp only [List.filterMap_cons, List.filter_cons, goodX, witness]
    split_ifs <;> simp_all

/-- **A selection is of good reruns at new values, compatible.** -/
theorem troundAt_sound (lp : LayoutProof M Chal Out) (c : Fin P → Chal) (b : α) (i : Fin M)
    (j : Fin P) (hi : lp.entry? = some i) (hj : idx i b = some j) {n : ℕ}
    {z : Option (List (Chal × α)) × ℕ}
    (hz : z ∈ support ((simulateQ (coins (S := ℕ) + counted T) (troundAt idx ver c b lp)).run n))
    {sel : List (Chal × α)} (hsel : z.1 = some sel) :
    sel.length = lp.sib ∧
    (∀ y ∈ sel, y.1 ≠ c j ∧ y.2 = T (Function.update c j y.1) ∧ idx i y.2 = some j ∧
      ver i y.2 y.1 = true ∧ lp.compat0 (c j) y.1 = true) ∧
    sel.Pairwise (fun z y => lp.compat0 z.1 y.1 = true) ∧ (sel.map Prod.fst).Nodup := by
  rw [troundAt_counted T idx ver lp c b i j hi hj, support_map] at hz
  obtain ⟨d, hd, rfl⟩ := hz
  simp only [selOf] at hsel
  split_ifs at hsel with hlen
  cases hsel
  set kids := d.filterMap (witness T idx ver i c j)
  obtain ⟨s, hs, hsub⟩ := greedySel_prefix lp.compat0 (c j) lp.sib [] kids
  simp only [List.nil_append] at hs
  have hval := greedySel_valid lp.compat0 (c j) lp.sib [] kids (by simp) List.Pairwise.nil
  have hnd : d.Nodup := ProbComp.nodup_of_mem_support_drawUntil _ _ _ _ rfl
    (Finset.nodup_toList _) d hd
  refine ⟨hlen, fun y hy => ?_, hval.2, ?_⟩
  · rw [hs] at hy
    obtain ⟨hyd, ha, hidx, hver⟩ := mem_witness T idx ver (hsub.subset hy)
    have hyp := ProbComp.mem_of_mem_support_drawUntil _ _ _ _ rfl d hd _ hyd
    exact ⟨mem_pool.mp hyp, ha, hidx, hver, hval.1 y (by rw [hs]; exact hy)⟩
  · rw [hs]
    refine (hsub.map Prod.fst).nodup ?_
    rw [map_fst_filterMap_witness]
    exact hnd.filter _

/-- **A round succeeds when the pool holds `need` good values**, given the slot's bound. -/
theorem troundAt_isSome_of_le (lp : LayoutProof M Chal Out) (c : Fin P → Chal) (b : α) (i : Fin M)
    (j : Fin P) (hi : lp.entry? = some i) (hj : idx i b = some j) (e : ℕ)
    (hneed : lp.need = lp.sib * e) (hself : ∀ x, lp.compat0 x x = false)
    (hcard : ∀ x, (Finset.univ.filter fun y => lp.compat0 x y = false).card ≤ e)
    (hle : lp.need ≤ (pool (c j)).countP (goodX T idx ver i c j)) {n : ℕ}
    {z : Option (List (Chal × α)) × ℕ}
    (hz : z ∈ support ((simulateQ (coins (S := ℕ) + counted T) (troundAt idx ver c b lp)).run n)) :
    z.1.isSome := by
  rw [troundAt_counted T idx ver lp c b i j hi hj, support_map] at hz
  obtain ⟨d, hd, rfl⟩ := hz
  have hc := ProbComp.countP_of_mem_support_drawUntil _ _ _ _ rfl d hd
  have hnd : d.Nodup := ProbComp.nodup_of_mem_support_drawUntil _ _ _ _ rfl
    (Finset.nodup_toList _) d hd
  set kids := d.filterMap (witness T idx ver i c j)
  have hlen : kids.length = lp.need := by
    have : kids.length = d.countP (goodX T idx ver i c j) := by
      rw [← List.length_map (f := Prod.fst), map_fst_filterMap_witness, List.countP_eq_length_filter]
    rw [this, hc]
    omega
  have hkn : (kids.map Prod.fst).Nodup := by
    rw [map_fst_filterMap_witness]; exact hnd.filter _
  have hne : ∀ y ∈ kids, y.1 ≠ c j := fun y hy => by
    obtain ⟨hyd, -⟩ := mem_witness T idx ver hy
    exact mem_pool.mp (ProbComp.mem_of_mem_support_drawUntil _ _ _ _ rfl d hd _ hyd)
  have := greedySel_length_eq lp.compat0 (c j) lp.sib e hself hcard kids hkn hne
    (by rw [hlen, hneed])
  simp only [selOf]
  rw [ite_eq_left this]
  rfl

/-- **The expected number of draws of a round.** -/
theorem expectedCalls_troundAt_le (lp : LayoutProof M Chal Out) (c : Fin P → Chal) (b : α)
    (i : Fin M) (j : Fin P) (hi : lp.entry? = some i) (hj : idx i b = some j) :
    expectedCalls ((simulateQ (coins (S := ℕ) + counted T) (troundAt idx ver c b lp)).run 0) ≤
      lp.need * (Fintype.card Chal : ℝ≥0∞) /
        ((pool (c j)).countP (goodX T idx ver i c j) + 1) := by
  rw [expectedCalls_eq_lintegral_counter, troundAt_counted T idx ver lp c b i j hi hj,
    Functor.map_map]
  simp only [Nat.zero_add]
  have h := ProbComp.lintegral_evalDist_length_drawUntil_le (goodX T idx ver i c j) lp.need
    (pool (c j))
  have hl : ((pool (c j)).length : ℝ≥0∞) + 1 = Fintype.card Chal := by
    exact_mod_cast length_pool_add_one (c j)
  rw [hl] at h
  exact h

end Socket
