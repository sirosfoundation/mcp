-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.ZKT.HiddenStep

/-!
# P3.10 (S3′_T) Hidden cache entries

**`hidden_cache`**: a run of the lazily sampled oracle from a cache `σ'` that extends `σ` has an
output within `Pr[a point cached in σ' but not in σ is queried]` of the run from `σ` (as
`hidden_entry`, for any number of hidden entries): the two handlers of `HiddenStep` agree off the
flag, and without the hidden entries the flag is set exactly when a hidden point ends up cached
(`hFc_inv`).
-/

open OracleComp OracleSpec ENNReal

namespace Socket

variable {H Chal : Type} [DecidableEq H] [SampleableType Chal]

/-- The flag of `hFc`: some hidden point is cached; and the cache only grows. -/
def FlagInv (σ σ' : Cache H Chal) (s : Cache H Chal × Bool) : Prop :=
  (s.2 = true ↔ ∃ y, (s.1 y).isSome ∧ (σ' y).isSome ∧ σ y = none) ∧
    ∀ y, (σ y).isSome → (s.1 y).isSome

theorem hFc_step (σ σ' : Cache H Chal) (t : (unifSpec + (H →ₒ Chal)).Domain)
    (s : Cache H Chal × Bool) (hs : FlagInv σ σ' s) :
    ∀ z ∈ support ((hFc σ' t).run s), FlagInv σ σ' z.2 := by
  intro z hz
  rcases t with n | x
  · simp only [hFc, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨a, -, rfl⟩ := hz; exact hs
  · cases hx : s.1 x with
    | some v =>
      simp only [hFc, StateT.run_mk, hx, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact hs
    | none =>
      simp only [hFc, StateT.run_mk, hx, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
      obtain ⟨v, -, rfl⟩ := hz
      obtain ⟨h1, h2⟩ := hs
      have hσx : σ x = none := by
        cases e : σ x with
        | none => rfl
        | some u => have := h2 x (by simp [e]); rw [hx] at this; cases this
      refine ⟨?_, fun y hy => ?_⟩
      · simp only [Bool.or_eq_true]
        constructor
        · rintro (hb | hc)
          · obtain ⟨y, hy1, hy2, hy3⟩ := h1.1 hb
            refine ⟨y, ?_, hy2, hy3⟩
            by_cases e : y = x
            · subst e; simp
            · simpa [Function.update_of_ne e] using hy1
          · exact ⟨x, by simp, hc, hσx⟩
        · rintro ⟨y, hy1, hy2, hy3⟩
          by_cases e : y = x
          · subst e; exact Or.inr hy2
          · exact Or.inl (h1.2 ⟨y, by simpa [Function.update_of_ne e] using hy1, hy2, hy3⟩)
      · by_cases e : y = x
        · subst e; simp
        · simpa [Function.update_of_ne e] using h2 y hy

theorem hFc_inv (σ σ' : Cache H Chal) {α : Type} :
    ∀ (oa : OracleComp (unifSpec + (H →ₒ Chal)) α) (s : Cache H Chal × Bool), FlagInv σ σ' s →
      ∀ z ∈ support ((simulateQ (hFc σ') oa).run s), FlagInv σ σ' z.2 := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s hs z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact hs
  | query_bind t f ih =>
    intro s hs z hz
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    exact ih y.1 y.2 (hFc_step σ σ' t s hs y hy) z hz

/-- **Hidden cache entries are seen only if one of their points is queried.** -/
theorem hidden_cache {α : Type} (oa : OracleComp (unifSpec + (H →ₒ Chal)) α)
    (σ σ' : Cache H Chal) (hext : ∀ x, (σ x).isSome → σ' x = σ x) :
    letI : MeasurableSpace α := ⊤
    measureETVDist (Prod.fst <$> (simulateQ roImpl oa).run σ')
      (Prod.fst <$> (simulateQ roImpl oa).run σ) ≤
      Pr{let z ← (simulateQ roImpl oa).run σ}[∃ x, (z.2 x).isSome ∧ (σ' x).isSome ∧ σ x = none] := by
  let : MeasurableSpace α := ⊤
  have e0 : projC σ' (σ, false) = σ' := by
    funext x
    cases e : σ x with
    | none => simp [projC, e]
    | some v => simp [projC, e, hext x (by simp [e])]
  have eG : (simulateQ roImpl oa).run σ' =
      Prod.map id (projC σ') <$> (simulateQ (hGc σ') oa).run (σ, false) := by
    rw [map_run_simulateQ_eq_of_query_map_eq _ _ _ (hGc_proj σ'), e0]
  have eF : (simulateQ roImpl oa).run σ =
      Prod.map id Prod.fst <$> (simulateQ (hFc σ') oa).run (σ, false) :=
    (map_run_simulateQ_eq_of_query_map_eq _ _ _ (hFc_proj σ') oa (σ, false)).symm
  have hagree := run_agree_off_bad' (hGc σ') (hFc σ') (fun s => s.2 = true) (fun _ => True)
    (fun t s hb z hz => hGc_absorb σ' t s hb z hz) (fun t s hb z hz => hFc_absorb σ' t s hb z hz)
    (fun t s _ hb p => hGc_hFc_agree σ' t s hb p) (fun _ _ _ _ _ _ _ => trivial) oa (σ, false)
    trivial (by simp)
  have hbad : Pr{let z ← (simulateQ (hGc σ') oa).run (σ, false)}[z.2.2 = true] ≤
      Pr{let z ← (simulateQ (hFc σ') oa).run (σ, false)}[z.2.2 = true] := by
    have h := hagree (fun _ => True)
    simp only [true_and] at h
    rw [prEvent_not_eq_one_sub, prEvent_not_eq_one_sub] at h
    exact le_of_eq ((ENNReal.sub_right_inj ENNReal.one_ne_top (prEvent_le_one _)
      (prEvent_le_one _)).1 h)
  have hA : (Prod.fst <$> (simulateQ roImpl oa).run σ') =
      (fun z => z.1) <$> (simulateQ (hGc σ') oa).run (σ, false) := by
    rw [eG, Functor.map_map]; rfl
  have hB : (Prod.fst <$> (simulateQ roImpl oa).run σ) =
      (fun z => z.1) <$> (simulateQ (hFc σ') oa).run (σ, false) := by
    rw [eF, Functor.map_map]; rfl
  have hP : Pr{let z ← (simulateQ roImpl oa).run σ}[∃ x, (z.2 x).isSome ∧ (σ' x).isSome ∧
        σ x = none] =
      Pr{let z ← (simulateQ (hFc σ') oa).run (σ, false)}[z.2.2 = true] := by
    rw [eF]
    simp only [Functor.map_map]
    refine prEvent_congr_of_support _ _ _ fun z hz => ?_
    have h0 : FlagInv σ σ' (σ, false) := by
      refine ⟨?_, fun y hy => hy⟩
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro y hy _ hn
      rw [hn] at hy
      cases hy
    have hI := hFc_inv σ σ' oa (σ, false) h0 z hz
    exact hI.1.symm
  rw [hA, hB, hP, measureETVDist_comm]
  refine measureETVDist_map_le_prEvent_of_agree ((simulateQ (hFc σ') oa).run (σ, false))
    ((simulateQ (hGc σ') oa).run (σ, false)) (fun z => z.1) (fun z => z.2.2 = true) ?_ hbad
  intro p
  exact (hagree p).symm

end Socket
