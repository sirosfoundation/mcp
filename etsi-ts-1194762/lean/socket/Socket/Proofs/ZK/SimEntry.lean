-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.ZK.Seq
import Socket.Proofs.ZK.Path
import Socket.Statements.S3Prime

/-!
# P2.16 (S3′) The simulated proofs of the statement

* `eSim_eq`: the statement's simulated attempts (`simEntry`, which **programs** the oracle) followed
  by a continuation are `eSim` (which records the transcript's entry only when it is not cached:
  the same, since programming leaves a cached point as it is);
* `simEntry_size`, `seqDep_size`, `simPresent_size`: a simulated proof programs at most one point
  (none without attempts), so a simulated presentation at most one per proof with attempts.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
  {S : StarSetting m Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [SampleableType Chal]
variable {h : Honest S}

omit [DecidableEq Chal] in
/-- **Simulated attempts, as `eSim`.** -/
theorem eSim_eq (Z : ZKSetup h) (i : Fin m) (k : Z.K) (s : Stmt i)
    (G : Option (Proof i) → OracleComp (unifSpec + (H →ₒ Chal)) Bool) :
    ∀ (n : ℕ) (σ : Cache H Chal), eSim (Z.ep i) (S.hashIn i) s (Z.sim i k s) G n σ =
      (Z.simEntry i k s n).run σ >>= fun z => Prod.fst <$> (simulateQ roImpl (G z.1)).run z.2
  | 0, σ => by simp [eSim, ZKSetup.simEntry]
  | n + 1, σ => by
      simp only [eSim, ZKSetup.simEntry, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
        bind_map_left]
      refine bind_congr fun r => ?_
      rcases r with _ | ⟨a, c, z⟩
      · simpa [postA] using eSim_eq Z i k s G n σ
      · cases hX : σ (S.hashIn i s a) <;> simp [postA, program, hX]

omit [DecidableEq Chal] [SampleableType Chal] in
theorem cacheSize_update {σ : Cache H Chal} {k : ℕ} (hσ : CacheSize σ k) (X : H) (c : Chal) :
    CacheSize (Function.update σ X (some c)) (k + 1) := by
  obtain ⟨l, hl, hm⟩ := hσ
  refine ⟨X :: l, by simp; omega, fun x hx => ?_⟩
  by_cases e : x = X
  · exact e ▸ List.mem_cons_self
  · rw [Function.update_of_ne e] at hx
    exact List.mem_cons_of_mem _ (hm x hx)

omit [DecidableEq Chal] [SampleableType Chal] in
theorem program_run (X : H) (c : Chal) (σ : Cache H Chal) :
    (program X c).run σ = match σ X with
      | some _ => pure (true, σ)
      | none => pure (false, Function.update σ X (some c)) := by
  simp only [program, StateT.run_bind, StateT.run_get, pure_bind]
  cases σ X <;> simp

omit [DecidableEq H] [DecidableEq Chal] [SampleableType Chal] in
theorem cacheSize_mono {σ : Cache H Chal} {n N : ℕ} (hσ : CacheSize σ n) (h : n ≤ N) :
    CacheSize σ N := by
  obtain ⟨l, hl, hm⟩ := hσ
  exact ⟨l, hl.trans h, hm⟩

omit [DecidableEq Chal] [SampleableType Chal] in
/-- A simulated proof programs at most one point, and none without attempts. -/
theorem simEntry_size (Z : ZKSetup h) (i : Fin m) (k : Z.K) (s : Stmt i) :
    ∀ (n : ℕ) (σ : Cache H Chal) (j : ℕ), CacheSize σ j →
      ∀ z ∈ support ((Z.simEntry i k s n).run σ), CacheSize z.2 (j + min n 1)
  | 0, σ, j, hσ, z, hz => by
      simp only [ZKSetup.simEntry, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simpa using hσ
  | n + 1, σ, j, hσ, z, hz => by
      simp only [ZKSetup.simEntry, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
        mem_support_bind_iff] at hz
      obtain ⟨r, -, hz⟩ := hz
      rcases r with _ | ⟨a, c, x⟩
      · exact cacheSize_mono (simEntry_size Z i k s n σ j hσ z hz) (by omega)
      · cases hX : σ (S.hashIn i s a) <;>
          simp only [StateT.run_bind, StateT.run_pure, pure_bind, program_run, hX, support_pure,
            Set.mem_singleton_iff] at hz <;> subst hz
        · exact cacheSize_mono (cacheSize_update hσ _ _) (by omega)
        · exact cacheSize_mono hσ (by omega)

omit [DecidableEq H] [DecidableEq Chal] [SampleableType Chal] in
/-- Stateful steps run in order, each growing the cache by at most `wq i`. -/
theorem seqDep_size : ∀ {n : ℕ} {β : Fin n → Type}
    (g : (i : Fin n) → StateT (Cache H Chal) ProbComp (β i)) (wq : Fin n → ℕ),
    (∀ i σ j, CacheSize σ j → ∀ z ∈ support ((g i).run σ), CacheSize z.2 (j + wq i)) →
    ∀ σ j, CacheSize σ j → ∀ z ∈ support ((seqDep g).run σ), CacheSize z.2 (j + ∑ i, wq i)
  | 0, _, _, _, _, σ, j, hσ, z, hz => by
      simp only [seqDep, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simpa using hσ
  | n + 1, β, g, wq, hg, σ, j, hσ, z, hz => by
      simp only [seqDep, StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
        support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨a, ha, r, hr, rfl⟩ := hz
      rw [Fin.sum_univ_succ, ← add_assoc]
      exact seqDep_size (β := fun i => β i.succ) (fun i => g i.succ) (fun i => wq i.succ)
        (fun i => hg i.succ) a.2 (j + wq 0) (hg 0 σ j hσ a ha) r hr

omit [DecidableEq Chal] [SampleableType Chal] in
/-- **A simulated presentation programs at most one point per proof with attempts.** -/
theorem simPresent_size (Z : ZKSetup h) (k : Z.K) (req : h.Req) (pin : Z.PubIn)
    (σ : Cache H Chal) (j : ℕ) (hσ : CacheSize σ j) :
    ∀ z ∈ support ((Z.simPresent k req pin).run σ),
      CacheSize z.2 (j + ∑ i, min (Z.ep i).tries 1) := by
  intro z hz
  simp only [ZKSetup.simPresent, StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc,
    pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨pb, -, r, hr, rfl⟩ := hz
  exact seqDep_size (β := fun i => Option (Proof i)) _ (fun i => min (Z.ep i).tries 1)
    (fun i σ j hσ => simEntry_size Z i k _ _ σ j hσ) σ j hσ r hr

end Socket
