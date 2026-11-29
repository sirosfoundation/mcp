/-
Copyright (c) 2024 Devon Tuma. All rights reserved.
Copyright (c) 2026 Devon Tuma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Devon Tuma, Quang Dao
SPDX-License-Identifier: Apache-2.0

Modified by The SIROS Foundation, 2026: the step cases of `unifFwd` and `roImpl` from the proof
of `FiatShamir.Fork.queryLog_length_le_of_nmaHashQueryBound` (VCVio/CryptoFoundations/FiatShamir/
Sigma/Fork.lean, VCV-io v4.31.0) stated as lemmas, and the induction of the private
`cache_mem_log` (VCVio/CryptoFoundations/FiatShamir/Sigma/KnowledgeExtraction.lean, VCV-io main
de1c84d6) generalized to any state invariant that cache misses preserve, on v4.31.0's names.
-/
import VCVio.CryptoFoundations.FiatShamir.Sigma.Fork

/-!
# 1.2 The lazily sampled random oracle: step lemmas and invariants

`FiatShamir.Fork.unifFwd + FiatShamir.Fork.roImpl` runs a computation against a lazily sampled
random oracle with state `(cache, log)`: a uniform query leaves the state unchanged; an oracle
query on a cached input returns the cached answer; on a miss it takes a fresh challenge, caches it
and appends the input to the log. Every state invariant that a cache miss preserves therefore
holds after the whole run (`run_inv`); instances: every cached input is in the log
(`missInv_cache_mem_log`, `cache_mem_log`), cached answers persist (`missInv_cached`), the log
only grows (`missInv_log_prefix`).
-/

open OracleComp OracleSpec

namespace Jx.RO

variable {M Commit Chal : Type} [DecidableEq M] [DecidableEq Commit]

/-- The lazily sampled random oracle with uniform forwarding. -/
noncomputable abbrev impl (M Commit Chal : Type) [DecidableEq M] [DecidableEq Commit] :
    QueryImpl (unifSpec + (M × Commit →ₒ Chal))
      (StateT (FiatShamir.Fork.simSt M Commit Chal)
        (OracleComp (FiatShamir.Fork.wrappedSpec Chal))) :=
  FiatShamir.Fork.unifFwd M Commit Chal + FiatShamir.Fork.roImpl M Commit Chal

/-- A uniform query leaves the state unchanged. -/
lemma unifFwd_run_state {n : ℕ} {st : FiatShamir.Fork.simSt M Commit Chal}
    {z : unifSpec.Range n × FiatShamir.Fork.simSt M Commit Chal}
    (hz : z ∈ support ((FiatShamir.Fork.unifFwd M Commit Chal n).run st)) : z.2 = st := by
  rcases st with ⟨cache, log⟩
  have hz' : z ∈ Set.range (fun u => (u, cache, log)) := by
    simpa [FiatShamir.Fork.unifFwd, support_map] using hz
  obtain ⟨u, rfl⟩ := hz'
  rfl

/-- An oracle query on a cached input returns the cached answer and keeps the state. -/
lemma roImpl_run_of_some (mc : M × Commit) (cache : (M × Commit →ₒ Chal).QueryCache)
    (log : List (M × Commit)) (v : Chal) (h : cache mc = some v) :
    (FiatShamir.Fork.roImpl M Commit Chal mc).run (cache, log) = pure (v, cache, log) := by
  simp [FiatShamir.Fork.roImpl, StateT.run_bind, StateT.run_get, h]

/-- The support of an oracle query on an input that is not cached: a fresh answer, cached, and
the input appended to the log. -/
lemma roImpl_run_of_none (mc : M × Commit) (cache : (M × Commit →ₒ Chal).QueryCache)
    (log : List (M × Commit)) (h : cache mc = none)
    {z : Chal × FiatShamir.Fork.simSt M Commit Chal}
    (hz : z ∈ support ((FiatShamir.Fork.roImpl M Commit Chal mc).run (cache, log))) :
    z.2 = (cache.cacheQuery mc z.1, log ++ [mc]) := by
  have hz' : z ∈ Set.range (fun u : Chal => (u, cache.cacheQuery mc u, log ++ [mc])) := by
    simpa [FiatShamir.Fork.roImpl, StateT.run_bind, StateT.run_get, h, StateT.run_set,
      support_map] using hz
  obtain ⟨u, rfl⟩ := hz'
  rfl

/-- After an oracle query on `mc`, the cache answers `mc` with the returned value, and the state
is unchanged (hit) or extended by `mc` (miss). -/
lemma roImpl_run_support (mc : M × Commit) (st : FiatShamir.Fork.simSt M Commit Chal)
    {z : Chal × FiatShamir.Fork.simSt M Commit Chal}
    (hz : z ∈ support ((FiatShamir.Fork.roImpl M Commit Chal mc).run st)) :
    z.2.1 mc = some z.1 ∧
      ((st.1 mc = some z.1 ∧ z.2 = st) ∨
        (st.1 mc = none ∧ z.2 = (st.1.cacheQuery mc z.1, st.2 ++ [mc]))) := by
  rcases st with ⟨cache, log⟩
  cases hc : cache mc with
  | some v =>
      rw [roImpl_run_of_some mc cache log v hc, mem_support_pure_iff] at hz
      subst hz
      exact ⟨hc, Or.inl ⟨hc, rfl⟩⟩
  | none =>
      have h2 := roImpl_run_of_none mc cache log hc hz
      refine ⟨?_, Or.inr ⟨hc, h2⟩⟩
      rw [h2]
      exact QueryCache.cacheQuery_self cache mc z.1

/-- A state invariant that every cache miss preserves. -/
def MissInv (Inv : FiatShamir.Fork.simSt M Commit Chal → Prop) : Prop :=
  ∀ (cache : (M × Commit →ₒ Chal).QueryCache) (log : List (M × Commit)) (mc : M × Commit)
    (v : Chal), Inv (cache, log) → cache mc = none → Inv (cache.cacheQuery mc v, log ++ [mc])

/-- One oracle query preserves a `MissInv` invariant. -/
theorem roImpl_run_inv {Inv : FiatShamir.Fork.simSt M Commit Chal → Prop} (hInv : MissInv Inv)
    (mc : M × Commit) (st : FiatShamir.Fork.simSt M Commit Chal) (hst : Inv st)
    {z : Chal × FiatShamir.Fork.simSt M Commit Chal}
    (hz : z ∈ support ((FiatShamir.Fork.roImpl M Commit Chal mc).run st)) : Inv z.2 := by
  rcases st with ⟨cache, log⟩
  rcases (roImpl_run_support mc (cache, log) hz).2 with ⟨_, h⟩ | ⟨hc, h⟩
  · rw [h]; exact hst
  · rw [h]; exact hInv cache log mc z.1 hst hc

/-- **Invariants of the lazily sampled oracle.** A `MissInv` invariant holds after any run
started in a state satisfying it. -/
theorem run_inv {Inv : FiatShamir.Fork.simSt M Commit Chal → Prop} (hInv : MissInv Inv)
    {α : Type} (oa : OracleComp (unifSpec + (M × Commit →ₒ Chal)) α)
    (st : FiatShamir.Fork.simSt M Commit Chal) (hst : Inv st)
    {z : α × FiatShamir.Fork.simSt M Commit Chal}
    (hz : z ∈ support ((simulateQ (impl M Commit Chal) oa).run st)) : Inv z.2 := by
  induction oa using OracleComp.inductionOn generalizing st z with
  | pure a =>
      obtain rfl : z = (a, st) := by simpa using hz
      exact hst
  | query_bind t k ih =>
      rw [simulateQ_query_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨us, hus, hz⟩ := hz
      refine ih us.1 us.2 ?_ hz
      cases t with
      | inl n =>
          rcases st with ⟨cache, log⟩
          have hus' : us ∈ Set.range (fun u => (u, cache, log)) := by
            simpa [QueryImpl.add_apply_inl, FiatShamir.Fork.unifFwd, support_map] using hus
          obtain ⟨u, rfl⟩ := hus'
          exact hst
      | inr mc =>
          change Chal × FiatShamir.Fork.simSt M Commit Chal at us
          change us ∈ support ((FiatShamir.Fork.roImpl M Commit Chal mc).run st) at hus
          exact roImpl_run_inv hInv mc st hst hus

/-- Every cached input is in the log (the invariant of VCV-io main's `cache_mem_log`). -/
theorem missInv_cache_mem_log :
    MissInv (fun s : FiatShamir.Fork.simSt M Commit Chal => ∀ t v, s.1 t = some v → t ∈ s.2) := by
  intro cache log mc v hinv _ t v' ht
  by_cases heq : t = mc
  · simp [heq]
  · have ht' : cache t = some v' := (QueryCache.cacheQuery_of_ne cache v heq).symm.trans ht
    exact List.mem_append_left _ (hinv t v' ht')

/-- A cached answer persists. -/
theorem missInv_cached (t : M × Commit) (v : Chal) :
    MissInv (fun s : FiatShamir.Fork.simSt M Commit Chal => s.1 t = some v) := by
  intro cache log mc v' ht hc
  have ht' : cache t = some v := ht
  have hne : t ≠ mc := by rintro rfl; rw [ht'] at hc; cases hc
  exact (QueryCache.cacheQuery_of_ne cache v' hne).trans ht'

/-- The log only grows. -/
theorem missInv_log_prefix (l₀ : List (M × Commit)) :
    MissInv (fun s : FiatShamir.Fork.simSt M Commit Chal => l₀ <+: s.2) := by
  intro cache log mc v h _
  exact h.trans (List.prefix_append _ _)

/-- Every cached input is in the log, after a run from the empty state (VCV-io main's
`cache_mem_log`). -/
theorem cache_mem_log {α : Type} (oa : OracleComp (unifSpec + (M × Commit →ₒ Chal)) α)
    {z : α × FiatShamir.Fork.simSt M Commit Chal}
    (hz : z ∈ support ((simulateQ (impl M Commit Chal) oa).run (∅, []))) :
    ∀ t v, z.2.1 t = some v → t ∈ z.2.2 :=
  run_inv missInv_cache_mem_log oa (∅, []) (by simp) hz

end Jx.RO
