-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Star.PosRun.Fused

/-!
# 2.2 Invariants of the fused positional run

Every step of `fusedImpl c` preserves
* `PosInv c`: the counter is the length of the log of fresh inputs; the input at log position `k`
  is cached with the answer `posAnswer c k`; every cached input is in the log;
* a cached answer (`cached_persists`), and a prefix of the log (`logPrefix_persists`).

`verify_cached`: after the verifier's queries `xs i`, each `xs i` is cached with the answer the
verifier received. `proveVerify_facts` combines them for a complete run.
-/

open OracleComp OracleSpec

namespace Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
variable [DecidableEq H] [Inhabited Chal] {n : ℕ} (c : Fin n → Chal)

/-- The invariant of the fused state. -/
def PosInv (s : FState H Chal) : Prop :=
  s.2 = s.1.2.length ∧
    (∀ k (hk : k < s.1.2.length), s.1.1 s.1.2[k] = some (posAnswer c k)) ∧
    ∀ x v, s.1.1 x = some v → x ∈ s.1.2

omit [DecidableEq H] in
theorem posInv_empty : PosInv c (((∅, []), 0) : FState H Chal) := by
  refine ⟨rfl, fun k hk => absurd hk (by simp), fun x v h => ?_⟩
  simp at h

/-- The support of one fused step: a coin leaves the state unchanged; a cached query returns
its answer; a fresh query is answered positionally, cached and logged. -/
theorem mem_support_fusedImpl (t : (VSpec H Chal).Domain) (s : FState H Chal)
    {z : (VSpec H Chal).Range t × FState H Chal}
    (hz : z ∈ support ((fusedImpl c t).run s)) :
    z.2 = s ∨ ∃ mc, t = .inr mc ∧ s.1.1 mc = none ∧
      z.2 = ((s.1.1.cacheQuery mc (posAnswer c s.2), s.1.2 ++ [mc]), s.2 + 1) := by
  rcases t with k | mc
  · rw [fusedImpl_inl_run, support_map] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact Or.inl rfl
  · cases h : s.1.1 mc with
    | some v =>
        rw [fusedImpl_inr_run_some c mc s h, support_pure, Set.mem_singleton_iff] at hz
        exact Or.inl (by rw [hz])
    | none =>
        rw [fusedImpl_inr_run_none c mc s h, support_pure, Set.mem_singleton_iff] at hz
        exact Or.inr ⟨mc, rfl, h, by rw [hz]⟩

theorem fusedImpl_preservesInv : QueryImpl.PreservesInv (fusedImpl (H := H) c) (PosInv c) := by
  intro t s hs z hz
  rcases mem_support_fusedImpl c t s hz with h | ⟨mc, -, hmc, h⟩
  · rw [h]; exact hs
  · rw [h]
    obtain ⟨hlen, hpos, hmem⟩ := hs
    refine ⟨by simp [hlen], fun k hk => ?_, fun x v hx => ?_⟩
    · simp only [List.length_append, List.length_singleton] at hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · rw [List.getElem_append_left hk]
        have hne : s.1.2[k] ≠ mc := by
          intro he; have := hpos k hk; rw [he, hmc] at this; cases this
        rw [QueryCache.cacheQuery_of_ne _ _ hne, hpos k hk]
      · rw [List.getElem_concat_length rfl, QueryCache.cacheQuery_self, hlen]
    · by_cases hxm : x = mc
      · simp [hxm]
      · rw [QueryCache.cacheQuery_of_ne _ _ hxm] at hx
        exact List.mem_append_left _ (hmem x v hx)

/-- A cached answer persists. -/
theorem cached_persists (x : Unit × H) (v : Chal) :
    QueryImpl.PreservesInv (fusedImpl (H := H) c) (fun s : FState H Chal => s.1.1 x = some v) := by
  intro t s hs z hz
  rcases mem_support_fusedImpl c t s hz with h | ⟨mc, -, hmc, h⟩
  · rw [h]; exact hs
  · rw [h]
    have hne : x ≠ mc := by rintro rfl; rw [hs] at hmc; cases hmc
    exact (QueryCache.cacheQuery_of_ne _ _ hne).trans hs

/-- The log only grows. -/
theorem logPrefix_persists (l₀ : List (Unit × H)) :
    QueryImpl.PreservesInv (fusedImpl (H := H) c) (fun s : FState H Chal => l₀ <+: s.1.2) := by
  intro t s hs z hz
  rcases mem_support_fusedImpl c t s hz with h | ⟨mc, -, -, h⟩
  · rw [h]; exact hs
  · rw [h]; exact hs.trans (List.prefix_append _ _)

/-- A query of `x` leaves `x` cached with the returned answer. -/
theorem fusedImpl_inr_cached (x : Unit × H) (s : FState H Chal) {z : Chal × FState H Chal}
    (hz : z ∈ support ((fusedImpl c (.inr x)).run s)) : z.2.1.1 x = some z.1 := by
  cases h : s.1.1 x with
  | some v =>
      rw [fusedImpl_inr_run_some c x s h, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]; exact h
  | none =>
      rw [fusedImpl_inr_run_none c x s h, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]; exact QueryCache.cacheQuery_self _ _ _

/-- After the verifier's queries `xs 0, …, xs (k - 1)`, each `xs i` is cached with the answer
the verifier received for it. -/
theorem verify_cached : ∀ (k : ℕ) (xs : Fin k → Unit × H) (s : FState H Chal)
    (z : (Fin k → Chal) × FState H Chal),
    z ∈ support ((simulateQ (fusedImpl c) (seqFin fun i =>
      (liftM ((VSpec H Chal).query (.inr (xs i))) : OracleComp (VSpec H Chal) Chal))).run s) →
    ∀ i, z.2.1.1 (xs i) = some (z.1 i)
  | 0, _, _, _, _ => fun i => i.elim0
  | k + 1, xs, s, z, hz => by
      simp only [seqFin, simulateQ_bind, simulateQ_pure, simulateQ_spec_query, StateT.run_bind,
        StateT.run_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨a, ha, r, hr, rfl⟩ := hz
      have h0 : r.2.1.1 (xs 0) = some a.1 :=
        OracleComp.simulateQ_run_preservesInv (fusedImpl c) _ (cached_persists c (xs 0) a.1)
          _ a.2 (fusedImpl_inr_cached c (xs 0) s ha) r hr
      have ih := verify_cached k (fun i => xs i.succ) a.2 r hr
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using h0
      · simpa using ih j

/-- **A complete fused run**: the final state satisfies `PosInv`, and each verifier hash input
`hashOf i o` is cached with the answer `ω i` the verifier received. -/
theorem proveVerify_facts (S : StarSetting m Stmt Proof Commit H Chal Out)
    (P : OracleComp (ProverSpec H Chal) Out)
    {z : (Out × (Fin m → Chal)) × FState H Chal}
    (hz : z ∈ support ((simulateQ (fusedImpl c) (proveVerify S P)).run ((∅, []), 0))) :
    PosInv c z.2 ∧ ∀ i, z.2.1.1 ((), S.hashOf i z.1.1) = some (z.1.2 i) := by
  refine ⟨OracleComp.simulateQ_run_preservesInv (fusedImpl c) _ (fusedImpl_preservesInv c)
    _ _ (posInv_empty c) z hz, ?_⟩
  simp only [proveVerify, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨y, -, w, hw, rfl⟩ := hz
  exact verify_cached c m (fun i => ((), S.hashOf i y.1)) y.2 w hw

end Star
