-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Star.PosRun.Inv

/-!
# 2.3 Query bounds and the positions of an accepted run

For a prover with at most `q` random-oracle queries:
* `proveVerify_isQueryBoundP`: the prover and the `m` verifier queries make at most `q + m`
  random-oracle queries;
* `liveRun_isQueryBoundP`: the lazily sampled run makes at most `q + m` challenge queries
  (`Sum.inr ()` of the wrapped oracle);
* `fused_log_length_le`: the fused positional run logs at most `q + m` fresh inputs;
* `runOut_idx`: every proof `i` has a position `j < q + m`; the `j`-th fresh input is
  `hashOf i o`, and the verifier received `c j` for it;
* `accRun_eq_accepts`: so `accRun` of the positional run is the honest acceptance `accepts o ω`.
-/

open OracleComp OracleSpec

namespace Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}

section bounds

variable [DecidableEq H]

omit [DecidableEq H] in
theorem liftProver_isQueryBoundP {α : Type} (P : OracleComp (ProverSpec H Chal) α) {q : ℕ}
    (h : IsQueryBoundP P (fun t => t.isRight = true) q) :
    IsQueryBoundP (liftProver P) (fun t => t.isRight = true) q := by
  refine IsQueryBoundP.simulateQ_of_step h (fun t ht => ?_) (fun t ht => ?_)
  · rcases t with k | x
    · simp at ht
    · exact (isQueryBoundP_query_iff _ _ 1).2 fun _ => Nat.one_pos
  · rcases t with k | x
    · exact (isQueryBoundP_query_iff _ _ 0).2 fun h' => by simp at h'
    · simp at ht

omit [DecidableEq H] in
theorem seqFin_query_isQueryBoundP : ∀ (k : ℕ) (xs : Fin k → Unit × H),
    IsQueryBoundP (seqFin fun i =>
      (liftM ((VSpec H Chal).query (.inr (xs i))) : OracleComp (VSpec H Chal) Chal))
      (fun t => t.isRight = true) k
  | 0, _ => by simp [seqFin]
  | k + 1, xs => by
      simp only [seqFin]
      have h1 : IsQueryBoundP
          (liftM ((VSpec H Chal).query (.inr (xs 0))) : OracleComp (VSpec H Chal) Chal)
          (fun t => t.isRight = true) 1 :=
        (isQueryBoundP_query_iff _ _ 1).2 fun _ => Nat.one_pos
      refine (isQueryBoundP_bind h1 fun _ _ =>
        isQueryBoundP_bind (seqFin_query_isQueryBoundP k fun i => xs i.succ)
          fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)

omit [DecidableEq H] in
/-- The prover and the `m` verifier queries make at most `q + m` random-oracle queries. -/
theorem proveVerify_isQueryBoundP (S : StarSetting m Stmt Proof Commit H Chal Out)
    (P : OracleComp (ProverSpec H Chal) Out) {q : ℕ}
    (h : IsQueryBoundP P (fun t => t.isRight = true) q) :
    IsQueryBoundP (proveVerify S P) (fun t => t.isRight = true) (q + m) := by
  refine (isQueryBoundP_bind (liftProver_isQueryBoundP P h) fun o _ =>
    isQueryBoundP_bind (seqFin_query_isQueryBoundP m fun i => ((), S.hashOf i o))
      fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)

/-- One step of the lazily sampled oracle makes at most one challenge query, and none for a
coin. -/
theorem ro_step_isQueryBoundP (t : (VSpec H Chal).Domain)
    (s : FiatShamir.Fork.SimState Unit H Chal) :
    IsQueryBoundP (((FiatShamir.Fork.unifForward Unit H Chal +
        FiatShamir.Fork.roImpl Unit H Chal) t).run s) (fun t => t.isRight = true)
      (if t.isRight = true then 1 else 0) := by
  rcases t with k | mc
  · simp only [QueryImpl.add_apply_inl, FiatShamir.Fork.unifForward]
    exact (isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 fun h' => by simp at h')
      fun _ _ => isQueryBoundP_pure _ _ 0)
  · rcases s with ⟨cache, log⟩
    cases h : cache mc with
    | some v =>
        simp [FiatShamir.Fork.roImpl, h, StateT.run_bind, StateT.run_get]
    | none =>
        simp [FiatShamir.Fork.roImpl, h, StateT.run_bind, StateT.run_get, StateT.run_set,
          FiatShamir.Fork.wrappedChallengeQuery]

/-- **The challenge-query bound**: the honest run of a `q`-bounded prover makes at most `q + m`
challenge queries. -/
theorem liveRun_isQueryBoundP (S : StarSetting m Stmt Proof Commit H Chal Out)
    (P : OracleComp (ProverSpec H Chal) Out) {q : ℕ}
    (h : IsQueryBoundP P (fun t => t.isRight = true) q) :
    IsQueryBoundP (liveRun S P) (fun t => t.isRight = true) (q + m) :=
  IsQueryBoundP.simulateQ_run_StateT_of_step (proveVerify_isQueryBoundP S P h)
    ro_step_isQueryBoundP _

end bounds

section positions

variable [DecidableEq H] [Inhabited Chal]

/-- The fused positional run logs at most `q + m` fresh inputs. -/
theorem fused_log_length_le {n : ℕ} (c : Fin n → Chal)
    (S : StarSetting m Stmt Proof Commit H Chal Out) (P : OracleComp (ProverSpec H Chal) Out)
    {q : ℕ} (h : IsQueryBoundP P (fun t => t.isRight = true) q)
    {z : (Out × (Fin m → Chal)) × FState H Chal}
    (hz : z ∈ support ((simulateQ (fusedImpl c) (proveVerify S P)).run ((∅, []), 0))) :
    z.2.1.2.length ≤ q + m := by
  have := IsQueryBoundP.cost_le_of_mem_support_run_simulateQ (impl := fusedImpl c)
    (fun s => s.1.2.length) (fun t _ s w hw => ?_) (fun t ht s w hw => ?_)
    (proveVerify_isQueryBoundP S P h) ((∅, []), 0) z hz
  · simpa using this
  · rcases mem_support_fusedImpl c t s hw with h' | ⟨mc, -, -, h'⟩ <;> simp [h']
  · rcases mem_support_fusedImpl c t s hw with h' | ⟨mc, rfl, -, h'⟩
    · simp [h']
    · simp at ht

omit [Inhabited Chal] in
/-- A position read by `posIdx` holds the input. -/
theorem posIdx_eq_some {n : ℕ} {log : List (Unit × H)} {x : H} {j : Fin n}
    (h : posIdx log x = some j) : ∃ hj : (j : ℕ) < log.length, log[(j : ℕ)] = ((), x) := by
  unfold posIdx at h
  cases hk : log.idxOf? ((), x) with
  | none => simp [hk] at h
  | some k =>
      simp only [hk] at h
      split_ifs at h with hkn
      cases h
      obtain ⟨hl, he, -⟩ := List.idxOf?_eq_some_iff.mp hk
      exact ⟨hl, he⟩

omit [Inhabited Chal] in
/-- A logged input has a position below any bound on the log's length. -/
theorem posIdx_of_mem {n : ℕ} {log : List (Unit × H)} {x : H} (hx : ((), x) ∈ log)
    (hlen : log.length ≤ n) :
    ∃ (j : Fin n) (hj : (j : ℕ) < log.length), posIdx log x = some j ∧ log[(j : ℕ)] = ((), x) := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (List.isSome_idxOf?.mpr hx)
  obtain ⟨hl, he, -⟩ := List.idxOf?_eq_some_iff.mp hk
  refine ⟨⟨k, lt_of_lt_of_le hl hlen⟩, hl, ?_, he⟩
  simp [posIdx, hk, lt_of_lt_of_le hl hlen]

/-- **Positions of a run.** For a `q`-bounded prover, every proof `i` of a positional run has a
position `j < q + m`: the `j`-th fresh input is `hashOf i o`, and the verifier's answer for it was
`c j`. -/
theorem runOut_idx (S : StarSetting m Stmt Proof Commit H Chal Out)
    (P : OracleComp (ProverSpec H Chal) Out) {q : ℕ}
    (h : IsQueryBoundP P (fun t => t.isRight = true) q) (c : Fin (q + m) → Chal)
    {z : (Out × (Fin m → Chal)) × FState H Chal}
    (hz : z ∈ support ((simulateQ (fusedImpl c) (proveVerify S P)).run ((∅, []), 0)))
    (i : Fin m) :
    ∃ (j : Fin (q + m)) (hj : (j : ℕ) < z.2.1.2.length),
      (runOut S q (z.1, z.2.1)).idx i = some j ∧ z.2.1.2[(j : ℕ)] = ((), S.hashOf i z.1.1) ∧
        z.1.2 i = c j := by
  obtain ⟨⟨-, hpos, hmem⟩, hver⟩ := proveVerify_facts c S P hz
  obtain ⟨j, hj, hidx, hlog⟩ :=
    posIdx_of_mem (n := q + m) (hmem _ _ (hver i)) (fused_log_length_le c S P h hz)
  refine ⟨j, hj, hidx, hlog, ?_⟩
  have h1 := hpos j hj
  rw [hlog, hver i] at h1
  simpa [posAnswer, j.isLt] using h1

/-- **Acceptance.** For a `q`-bounded prover, the positional run is accepted (`accRun`) exactly
when the honest verifier accepts its output with the answers it received. -/
theorem accRun_eq_accepts [DecidableEq Chal] (S : StarSetting m Stmt Proof Commit H Chal Out)
    (P : OracleComp (ProverSpec H Chal) Out) {q : ℕ}
    (h : IsQueryBoundP P (fun t => t.isRight = true) q) (c : Fin (q + m) → Chal)
    {z : (Out × (Fin m → Chal)) × FState H Chal}
    (hz : z ∈ support ((simulateQ (fusedImpl c) (proveVerify S P)).run ((∅, []), 0))) :
    accRun S c (runOut S q (z.1, z.2.1)) = S.accepts z.1.1 z.1.2 := by
  unfold accRun StarSetting.accepts
  refine congrArg (S.ok z.1.1 && ·) (congrArg (List.finRange m).all (funext fun i => ?_))
  obtain ⟨j, -, hidx, -, hω⟩ := runOut_idx S P h c hz i
  have hidx' : posIdx z.2.1.2 (S.hashOf i z.1.1) = some j := hidx
  rw [hidx]
  simp [goodAt, hidx', hω, runOut]

end positions

end Star
