-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.ZKT.Path
import Socket.Statements.S3PrimeTree

/-!
# P3.18 (S3′_T) The simulated proofs of the statement

* `eSimT_eq`: the statement's simulated attempts (`simEntry`, which **programs** the oracle at the
  transcript's `μ` points) followed by a continuation are `eSimT` (`progAll_run`);
* `cacheSize_progAll`, `simEntryT_size`, `simPresentT_size`: a simulated proof programs at most
  `μ` points (none without attempts), so a simulated presentation at most `μ_t` per proof `t` with
  attempts.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

variable {n : ℕ} {PStmt PProof : Fin n → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [SampleableType Chal]
variable {h : HonestT n PStmt PProof H Chal Out}

omit [DecidableEq Chal] [SampleableType Chal] in
theorem program_seq_run {m : ℕ} {β : Fin m → Type} (hin : (r : Fin m) → β r → H)
    (σ : Cache H Chal) (tr : (r : Fin m) → β r × Chal) {α : Type} (x : α) :
    (do
      let _ ← seqDep (M := StateT (Cache H Chal) ProbComp) (β := fun _ => Bool) fun r =>
        program (hin r (tr r).1) (tr r).2
      pure x : StateT (Cache H Chal) ProbComp α).run σ = pure (x, progAll hin σ tr) := by
  have e := progAll_run hin σ tr
  rw [StateT.run_bind]
  simp only [StateT.run_pure]
  rw [show ((seqDep (M := StateT (Cache H Chal) ProbComp) (β := fun _ => Bool) fun r =>
      program (hin r (tr r).1) (tr r).2).run σ >>= fun p => pure (x, p.2)) =
    (fun c => (x, c)) <$> (Prod.snd <$> (seqDep (M := StateT (Cache H Chal) ProbComp)
      (β := fun _ => Bool) fun r => program (hin r (tr r).1) (tr r).2).run σ) by
    simp [map_eq_bind_pure_comp], e, map_pure]

omit [DecidableEq Chal] in
/-- **Simulated attempts, as `eSimT`.** -/
theorem eSimT_eq (Z : ZKSetupT h) (t : Fin n) (k : Z.K) (s : PStmt t)
    (G : Option (PProof t) → OracleComp (unifSpec + (H →ₒ Chal)) Bool) :
    ∀ (j : ℕ) (σ : Cache H Chal), eSimT (Z.rp t) (Z.hin t) s (Z.sim t k s) G j σ =
      (Z.simEntry t k s j).run σ >>= fun z => Prod.fst <$> (simulateQ roImpl (G z.1)).run z.2
  | 0, σ => by simp [eSimT, ZKSetupT.simEntry]
  | j + 1, σ => by
      simp only [eSimT, ZKSetupT.simEntry, StateT.run_bind, StateT.run_lift, bind_assoc,
        pure_bind, bind_map_left]
      refine bind_congr fun r => ?_
      rcases r with _ | ⟨tr, z⟩
      · simpa [postT] using eSimT_eq Z t k s G j σ
      · simp only [postT]
        rw [program_seq_run, pure_bind]

omit [DecidableEq Chal] [SampleableType Chal] in
theorem cacheSize_progAll : ∀ {m : ℕ} {β : Fin m → Type} (hin : (r : Fin m) → β r → H)
    (σ : Cache H Chal) (tr : (r : Fin m) → β r × Chal) (k : ℕ), CacheSize σ k →
    CacheSize (progAll hin σ tr) (k + m)
  | 0, _, _, σ, _, k, hσ => by simpa [progAll] using hσ
  | m + 1, β, hin, σ, tr, k, hσ => by
      simp only [progAll]
      have h1 : CacheSize (match σ (hin 0 (tr 0).1) with
          | some _ => σ
          | none => Function.update σ (hin 0 (tr 0).1) (some (tr 0).2)) (k + 1) := by
        cases σ (hin 0 (tr 0).1) with
        | some _ => exact cacheSize_mono hσ (by omega)
        | none => exact cacheSize_update hσ _ _
      have := cacheSize_progAll (β := fun r => β r.succ) (fun r => hin r.succ) _
        (fun r => tr r.succ) _ h1
      exact cacheSize_mono this (by omega)

omit [DecidableEq Chal] [SampleableType Chal] in
/-- A simulated proof programs at most `μ` points, and none without attempts. -/
theorem simEntryT_size (Z : ZKSetupT h) (t : Fin n) (k : Z.K) (s : PStmt t) :
    ∀ (j : ℕ) (σ : Cache H Chal) (i : ℕ), CacheSize σ i →
      ∀ z ∈ support ((Z.simEntry t k s j).run σ), CacheSize z.2 (i + min j 1 * Z.μ t)
  | 0, σ, i, hσ, z, hz => by
      simp only [ZKSetupT.simEntry, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simpa using hσ
  | j + 1, σ, i, hσ, z, hz => by
      simp only [ZKSetupT.simEntry, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind,
        mem_support_bind_iff] at hz
      obtain ⟨r, -, hz⟩ := hz
      rcases r with _ | ⟨tr, x⟩
      · refine cacheSize_mono (simEntryT_size Z t k s j σ i hσ z hz) ?_
        have : min j 1 ≤ min (j + 1) 1 := by omega
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ this) _
      · simp only [program_seq_run, support_pure, Set.mem_singleton_iff] at hz
        subst hz
        have hA := cacheSize_progAll (fun r => Z.hin t r s) σ tr i hσ
        exact cacheSize_mono hA (by simp)

omit [DecidableEq Chal] [SampleableType Chal] in
/-- **A simulated presentation programs at most `μ_t` points per proof `t` with attempts.** -/
theorem simPresentT_size (Z : ZKSetupT h) (k : Z.K) (req : h.Req) (pin : Z.PubIn)
    (σ : Cache H Chal) (j : ℕ) (hσ : CacheSize σ j) :
    ∀ z ∈ support ((Z.simPresent k req pin).run σ),
      CacheSize z.2 (j + ∑ t, min (Z.rp t).tries 1 * Z.μ t) := by
  intro z hz
  simp only [ZKSetupT.simPresent, StateT.run_bind, StateT.run_lift, StateT.run_pure, bind_assoc,
    pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨pb, -, r, hr, rfl⟩ := hz
  exact seqDep_size (β := fun t => Option (PProof t)) _ (fun t => min (Z.rp t).tries 1 * Z.μ t)
    (fun t σ j hσ => simEntryT_size Z t k _ _ σ j hσ) σ j hσ r hr

end Socket
