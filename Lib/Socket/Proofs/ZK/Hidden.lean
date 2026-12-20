-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.ZK.Until
import Socket.Proofs.Derived.Proj

/-!
# P2.10 (S3′) A hidden cache entry

**`hidden_entry`**: a run of the lazily sampled oracle from a cache with an extra entry `X ↦ c`
(not cached before) has an output within `Pr[X is queried]` of the run without it, whatever `c`.
Two handlers on the cache and a flag: `hG` answers `X` with `c` (it is the oracle with the entry),
`hF` samples it (the oracle without); both set the flag when `X` is first asked, and they agree on
every event off the flag (`run_agree_off_bad'`). Without the entry the flag is set exactly when
`X` ends up cached.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

variable {H Chal : Type} [DecidableEq H] [SampleableType Chal]

/-- The oracle with a hidden entry `X ↦ c`, flagging the first query at `X`. -/
noncomputable def hG (X : H) (c : Chal) :
    QueryImpl (unifSpec + (H →ₒ Chal)) (StateT (Cache H Chal × Bool) ProbComp) :=
  fun t => match t with
    | .inl n => StateT.mk fun s => (fun a => (a, s)) <$> (liftM (unifSpec.query n) : ProbComp _)
    | .inr x => StateT.mk fun s => match s.1 x with
      | some v => pure (v, s)
      | none => if x = X then pure (c, (Function.update s.1 X (some c), true)) else do
          let v ← $ᵗ Chal
          pure (v, (Function.update s.1 x (some v), s.2))

/-- The oracle without it, flagging the first query at `X`. -/
noncomputable def hF (X : H) :
    QueryImpl (unifSpec + (H →ₒ Chal)) (StateT (Cache H Chal × Bool) ProbComp) :=
  fun t => match t with
    | .inl n => StateT.mk fun s => (fun a => (a, s)) <$> (liftM (unifSpec.query n) : ProbComp _)
    | .inr x => StateT.mk fun s => match s.1 x with
      | some v => pure (v, s)
      | none => do
          let v ← $ᵗ Chal
          pure (v, (Function.update s.1 x (some v), s.2 || decide (x = X)))

/-- The cache `hG` stands for. -/
def projG (X : H) (c : Chal) (s : Cache H Chal × Bool) : Cache H Chal :=
  if s.1 X = none then Function.update s.1 X (some c) else s.1

theorem hG_proj (X : H) (c : Chal) (t : (unifSpec + (H →ₒ Chal)).Domain)
    (s : Cache H Chal × Bool) :
    Prod.map id (projG X c) <$> (hG X c t).run s = (roImpl t).run (projG X c s) := by
  rcases t with n | x
  · simp [hG, roImpl, projG]
  · by_cases hX : s.1 X = none
    · cases hx : s.1 x with
      | some v =>
        have hne : x ≠ X := fun e => by rw [e, hX] at hx; cases hx
        simp [hG, projG, hX, hx, roImpl, Derived.roStep_run_cached _ _
          (show Function.update s.1 X (some c) x = some v by rw [Function.update_of_ne hne, hx])]
      | none =>
        by_cases e : x = X
        · subst e
          simp [hG, projG, hX, roImpl, Derived.roStep_run_cached _ _
            (show Function.update s.1 x (some c) x = some c by simp)]
        · have hx' : Function.update s.1 X (some c) x = none := by
            rw [Function.update_of_ne e, hx]
          simp only [hG, projG, hX, hx, e, StateT.run_mk, ↓reduceIte, roImpl,
            roStep_run_fresh _ _ hx', map_bind, map_pure, Prod.map, id]
          rw [map_eq_bind_pure_comp]
          refine bind_congr fun v => ?_
          simp only [Function.comp, Function.update_of_ne (Ne.symm e), hX, ↓reduceIte,
            Function.update_comm e]
    · cases hx : s.1 x with
      | some v => simp [hG, projG, hX, hx, roImpl, Derived.roStep_run_cached _ _ hx]
      | none =>
        have e : x ≠ X := fun e => hX (e ▸ hx)
        simp only [hG, projG, hX, hx, e, StateT.run_mk, ↓reduceIte, roImpl,
          roStep_run_fresh _ _ hx, map_bind, map_pure, Prod.map, id]
        rw [map_eq_bind_pure_comp]
        refine bind_congr fun v => ?_
        simp [Function.update_of_ne (Ne.symm e), hX]

theorem hF_proj (X : H) (t : (unifSpec + (H →ₒ Chal)).Domain) (s : Cache H Chal × Bool) :
    Prod.map id Prod.fst <$> (hF X t).run s = (roImpl t).run s.1 := by
  rcases t with n | x
  · simp [hF, roImpl]
  · cases hx : s.1 x with
    | some v => simp [hF, hx, roImpl, Derived.roStep_run_cached _ _ hx]
    | none =>
      simp only [hF, hx, StateT.run_mk, roImpl, roStep_run_fresh _ _ hx, map_bind, map_pure]
      rw [map_eq_bind_pure_comp]
      rfl

theorem hG_absorb (X : H) (c : Chal) (t : (unifSpec + (H →ₒ Chal)).Domain)
    (s : Cache H Chal × Bool) (hb : s.2 = true) :
    ∀ z ∈ support ((hG X c t).run s), z.2.2 = true := by
  intro z hz
  rcases t with n | x
  · simp only [hG, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨a, -, rfl⟩ := hz; exact hb
  · cases hx : s.1 x with
    | some v =>
      simp only [hG, StateT.run_mk, hx, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact hb
    | none =>
      by_cases e : x = X
      · subst e
        simp only [hG, StateT.run_mk, hx, ↓reduceIte, support_pure,
          Set.mem_singleton_iff] at hz
        subst hz; rfl
      · simp only [hG, StateT.run_mk, hx, e, ↓reduceIte, mem_support_bind_iff, support_pure,
          Set.mem_singleton_iff] at hz
        obtain ⟨v, -, rfl⟩ := hz; exact hb

theorem hF_step (X : H) (t : (unifSpec + (H →ₒ Chal)).Domain) (s : Cache H Chal × Bool) :
    ∀ z ∈ support ((hF X t).run s), (z.2.2 = (s.2 || (decide ((s.1 X).isSome = false) &&
      (z.2.1 X).isSome))) ∧ (∀ h, (s.1 h).isSome → (z.2.1 h).isSome) := by
  intro z hz
  rcases t with n | x
  · simp only [hF, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨a, -, rfl⟩ := hz
    cases s.1 X <;> simp
  · cases hx : s.1 x with
    | some v =>
      simp only [hF, StateT.run_mk, hx, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      cases s.1 X <;> simp
    | none =>
      simp only [hF, StateT.run_mk, hx, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
      obtain ⟨v, -, rfl⟩ := hz
      refine ⟨?_, fun h hh => ?_⟩
      · by_cases e : x = X
        · subst e; simp [hx]
        · simp [e, Function.update_of_ne (Ne.symm e)]
      · by_cases e : h = x
        · subst e; simp
        · simpa [Function.update_of_ne e] using hh

theorem hG_hF_agree (X : H) (c : Chal) (t : (unifSpec + (H →ₒ Chal)).Domain)
    (s : Cache H Chal × Bool) (_hb : ¬ s.2 = true)
    (p : (unifSpec + (H →ₒ Chal)).Range t × (Cache H Chal × Bool) → Prop) :
    Pr{let z ← (hG X c t).run s}[p z ∧ ¬ z.2.2 = true] =
      Pr{let z ← (hF X t).run s}[p z ∧ ¬ z.2.2 = true] := by
  rcases t with n | x
  · rfl
  · cases hx : s.1 x with
    | some v => simp [hG, hF, hx]
    | none =>
      by_cases e : x = X
      · subst e
        simp [hG, hF, hx]
      · simp [hG, hF, hx, e]

theorem hF_inv (X : H) {α : Type} : ∀ (oa : OracleComp (unifSpec + (H →ₒ Chal)) α)
    (s : Cache H Chal × Bool), s.2 = (s.1 X).isSome →
      ∀ z ∈ support ((simulateQ (hF X) oa).run s), z.2.2 = (z.2.1 X).isSome := by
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
    refine ih y.1 y.2 ?_ z hz
    obtain ⟨h1, h2⟩ := hF_step X t s y hy
    rw [h1, hs]
    cases h : s.1 X with
    | some v => simp [h2 X (by simp [h])]
    | none => simp

/-- **A hidden entry is seen only if its point is queried.** -/
theorem hidden_entry {α : Type} (oa : OracleComp (unifSpec + (H →ₒ Chal)) α)
    (σ : Cache H Chal) (X : H) (c : Chal) (hX : σ X = none) :
    letI : MeasurableSpace α := ⊤
    measureETVDist (Prod.fst <$> (simulateQ roImpl oa).run (Function.update σ X (some c)))
      (Prod.fst <$> (simulateQ roImpl oa).run σ) ≤
      Pr{let z ← (simulateQ roImpl oa).run σ}[(z.2 X).isSome] := by
  let : MeasurableSpace α := ⊤
  have eG : (simulateQ roImpl oa).run (Function.update σ X (some c)) =
      Prod.map id (projG X c) <$> (simulateQ (hG X c) oa).run (σ, false) := by
    rw [map_run_simulateQ_eq_of_query_map_eq _ _ _ (hG_proj X c)]
    simp [projG, hX]
  have eF : (simulateQ roImpl oa).run σ =
      Prod.map id Prod.fst <$> (simulateQ (hF X) oa).run (σ, false) :=
    (map_run_simulateQ_eq_of_query_map_eq _ _ _ (hF_proj X) oa (σ, false)).symm
  have hagree := run_agree_off_bad' (hG X c) (hF X) (fun s => s.2 = true) (fun _ => True)
    (fun t s hb z hz => hG_absorb X c t s hb z hz)
    (fun t s hb z hz => by rw [(hF_step X t s z hz).1, hb]; rfl)
    (fun t s _ hb p => hG_hF_agree X c t s hb p) (fun _ _ _ _ _ _ _ => trivial) oa (σ, false)
    trivial (by simp)
  have hbad : Pr{let z ← (simulateQ (hG X c) oa).run (σ, false)}[z.2.2 = true] ≤
      Pr{let z ← (simulateQ (hF X) oa).run (σ, false)}[z.2.2 = true] := by
    have h := hagree (fun _ => True)
    simp only [true_and] at h
    rw [prEvent_not_eq_one_sub, prEvent_not_eq_one_sub] at h
    exact le_of_eq ((ENNReal.sub_right_inj ENNReal.one_ne_top (prEvent_le_one _)
      (prEvent_le_one _)).1 h)
  have hA : (Prod.fst <$> (simulateQ roImpl oa).run (Function.update σ X (some c))) =
      (fun z => z.1) <$> (simulateQ (hG X c) oa).run (σ, false) := by
    rw [eG, Functor.map_map]; rfl
  have hB : (Prod.fst <$> (simulateQ roImpl oa).run σ) =
      (fun z => z.1) <$> (simulateQ (hF X) oa).run (σ, false) := by
    rw [eF, Functor.map_map]; rfl
  have hP : Pr{let z ← (simulateQ roImpl oa).run σ}[(z.2 X).isSome] =
      Pr{let z ← (simulateQ (hF X) oa).run (σ, false)}[z.2.2 = true] := by
    rw [eF]
    simp only [Functor.map_map]
    refine prEvent_congr_of_support _ _ _ fun z hz => ?_
    rw [hF_inv X oa (σ, false) (by simp [hX]) z hz]
    simp
  rw [hA, hB, hP, measureETVDist_comm]
  refine measureETVDist_map_le_prEvent_of_agree ((simulateQ (hF X) oa).run (σ, false))
    ((simulateQ (hG X c) oa).run (σ, false)) (fun z => z.1) (fun z => z.2.2 = true) ?_ hbad
  intro p
  exact (hagree p).symm

end Socket
