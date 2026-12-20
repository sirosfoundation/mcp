-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Tree1.Round

/-!
# P4.4 (XT₁) The tree algorithm on a table

* `run_treeCore`: the centre, then, if accepted, the proofs' rounds in order (`untilFail`);
* `untilFail_isSome_of`: rounds in order all succeed when each always succeeds;
* `treeCore_shape`: an output has an accepted centre and, per proof, a valid selection at the
  position of its entry (`troundAt_sound`).
-/

open OracleComp OracleSpec Rewinding ENNReal

namespace Socket

open Star

variable {M : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
variable [DecidableEq Chal] [Fintype Chal] {P n : ℕ} {α : Type}
  (T : (Fin P → Chal) → α) (lay : Fin n → LayoutProof M Chal Out)
  (acc : (Fin P → Chal) → α → Bool) (idx : Fin M → α → Option (Fin P))
  (ver : Fin M → α → Chal → Bool)

/-- **The tree algorithm on a table.** -/
theorem run_treeCore [SampleableType Chal] :
    (simulateQ (coins (S := ℕ) + counted T) (treeCore lay acc idx ver)).run 0 =
      ($ᵗ (Fin P → Chal) : ProbComp (Fin P → Chal)) >>= fun c =>
        if acc c (T c) = true then
          (fun z => (z.1.map fun rs => (c, T c, rs), z.2)) <$>
            (simulateQ (coins (S := ℕ) + counted T)
              (untilFail fun t => troundAt idx ver c (T c) (lay t))).run 1
        else pure (none, 1) := by
  simp only [treeCore, simulateQ_bind, StateT.run_bind, QueryImpl.simulateQ_add_liftComp_left,
    coins_run, bind_map_left]
  refine bind_congr fun c => ?_
  simp only [look, QueryImpl.simulateQ_add_liftM_query_right, counted, StateT.run_bind,
    StateT.run_modify, StateT.run_pure, pure_bind]
  split_ifs <;> simp [simulateQ_map, StateT.run_map]

omit [DecidableEq Chal] [Fintype Chal] in
/-- **Rounds in order all succeed** when each one always succeeds. -/
theorem untilFail_isSome_of {Q β : Type} (T' : Q → α) : ∀ {m : ℕ}
    (rounds : Fin m → OracleComp (unifSpec + rerunSpec Q α) (Option β)),
    (∀ i s, ∀ z ∈ support ((simulateQ (coins (S := ℕ) + counted T') (rounds i)).run s),
      z.1.isSome) →
    ∀ s, ∀ z ∈ support ((simulateQ (coins (S := ℕ) + counted T') (untilFail rounds)).run s),
      z.1.isSome
  | 0, _, _, s, z, hz => by
      simp only [untilFail, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz; rfl
  | m + 1, rounds, hq, s, z, hz => by
      rw [run_untilFail_succ, mem_support_bind_iff] at hz
      obtain ⟨z₀, hz₀, hz⟩ := hz
      have h0 := hq 0 s z₀ hz₀
      rcases z₀ with ⟨_ | a, k⟩
      · simp at h0
      · simp only [support_map, Set.mem_image] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        have ih := untilFail_isSome_of T' (fun i => rounds i.succ) (fun i => hq i.succ) k y hy
        simp only [Option.isSome_map, ih]

/-- **The shape of an output.** -/
theorem treeCore_shape [SampleableType Chal] (e : Fin n → Fin M)
    (he : ∀ t, (lay t).entry? = some (e t))
    {z : Option ((Fin P → Chal) × α × (Fin n → List (Chal × α))) × ℕ}
    (hz : z ∈ support ((simulateQ (coins (S := ℕ) + counted T) (treeCore lay acc idx ver)).run 0))
    {c : Fin P → Chal} {b : α} {rs : Fin n → List (Chal × α)} (h : z.1 = some (c, b, rs)) :
    b = T c ∧ acc c (T c) = true ∧ ∀ t, ∃ j, idx (e t) (T c) = some j ∧
      (rs t).length = (lay t).sib ∧
      (∀ y ∈ rs t, y.1 ≠ c j ∧ y.2 = T (Function.update c j y.1) ∧ idx (e t) y.2 = some j ∧
        ver (e t) y.2 y.1 = true ∧ (lay t).compat0 (c j) y.1 = true) ∧
      (rs t).Pairwise (fun z y => (lay t).compat0 z.1 y.1 = true) ∧
      ((rs t).map Prod.fst).Nodup := by
  rw [run_treeCore, mem_support_bind_iff] at hz
  obtain ⟨c', -, hz⟩ := hz
  split_ifs at hz with hacc
  · rw [support_map, Set.mem_image] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    cases hy1 : y.1 with
    | none => simp [hy1] at h
    | some rs' =>
      simp only [hy1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      refine ⟨rfl, hacc, fun t => ?_⟩
      obtain ⟨s₁, z₁, hz₁, h₁⟩ := untilFail_sound T _ 1 hy rs' hy1 t
      have hz₁' := hz₁
      unfold troundAt at hz₁'
      rw [he t] at hz₁'
      cases hj : idx (e t) (T c') with
      | none =>
        simp only [hj, simulateQ_pure, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hz₁'
        rw [hz₁'] at h₁; cases h₁
      | some j =>
        obtain ⟨hlen, hall, hpw, hnd⟩ :=
          troundAt_sound T idx ver (lay t) c' (T c') (e t) j (he t) hj hz₁ h₁
        exact ⟨j, rfl, hlen, hall, hpw, hnd⟩
  · rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    cases h

end Socket
