-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.ZK.Hidden

/-!
# P3.9 (S3′_T) Hidden cache entries: the two oracles

For a cache `σ'` extending `σ` (its extra points are the hidden entries), two handlers on the
cache and a flag: `hGc` answers a hidden point from `σ'` (it is the oracle from `σ'`, through
`projC`: the cache with the hidden entries filled in, `hGc_proj`), `hFc` samples it (the oracle
from `σ`, `hFc_proj`); both set the flag when a hidden point is first asked and keep it
(`hGc_absorb`, `hFc_absorb`), and they agree on every event off the flag (`hGc_hFc_agree`).
-/

open OracleComp OracleSpec ENNReal

namespace Socket

variable {H Chal : Type} [DecidableEq H] [SampleableType Chal]

/-- The oracle with the hidden entries of `σ'`, flagging the first query at one. -/
noncomputable def hGc (σ' : Cache H Chal) :
    QueryImpl (unifSpec + (H →ₒ Chal)) (StateT (Cache H Chal × Bool) ProbComp) :=
  fun t => match t with
    | .inl n => StateT.mk fun s => (fun a => (a, s)) <$> (liftM (unifSpec.query n) : ProbComp _)
    | .inr x => StateT.mk fun s => match s.1 x with
      | some v => pure (v, s)
      | none => match σ' x with
        | some c => pure (c, (Function.update s.1 x (some c), true))
        | none => do
          let v ← $ᵗ Chal
          pure (v, (Function.update s.1 x (some v), s.2))

/-- The oracle without them, flagging the first query at one. -/
noncomputable def hFc (σ' : Cache H Chal) :
    QueryImpl (unifSpec + (H →ₒ Chal)) (StateT (Cache H Chal × Bool) ProbComp) :=
  fun t => match t with
    | .inl n => StateT.mk fun s => (fun a => (a, s)) <$> (liftM (unifSpec.query n) : ProbComp _)
    | .inr x => StateT.mk fun s => match s.1 x with
      | some v => pure (v, s)
      | none => do
          let v ← $ᵗ Chal
          pure (v, (Function.update s.1 x (some v), s.2 || (σ' x).isSome))

/-- The cache `hGc` stands for: the hidden entries filled in. -/
def projC (σ' : Cache H Chal) (s : Cache H Chal × Bool) : Cache H Chal :=
  fun x => (s.1 x).or (σ' x)

omit [SampleableType Chal] in
theorem projC_update (σ' : Cache H Chal) (s : Cache H Chal × Bool) (x : H) (v : Chal)
    (hx : s.1 x = none) (hv : σ' x = none ∨ σ' x = some v) (b : Bool) :
    projC σ' (Function.update s.1 x (some v), b) = Function.update (projC σ' s) x (some v) := by
  funext y
  by_cases e : y = x
  · subst e
    simp [projC]
  · simp [projC, Function.update_of_ne e]

theorem hGc_proj (σ' : Cache H Chal) (t : (unifSpec + (H →ₒ Chal)).Domain)
    (s : Cache H Chal × Bool) :
    Prod.map id (projC σ') <$> (hGc σ' t).run s = (roImpl t).run (projC σ' s) := by
  rcases t with n | x
  · simp [hGc, roImpl]
  · cases hx : s.1 x with
    | some v =>
      simp [hGc, hx, roImpl, Derived.roStep_run_cached _ _
        (show projC σ' s x = some v by simp [projC, hx])]
    | none =>
      cases hc : σ' x with
      | some c =>
        have e : projC σ' (Function.update s.1 x (some c), true) = projC σ' s := by
          rw [projC_update σ' s x c hx (Or.inr hc)]
          funext y
          by_cases e : y = x
          · subst e; simp [projC, hx, hc]
          · simp [Function.update_of_ne e]
        simp [hGc, hx, hc, roImpl, e, Derived.roStep_run_cached _ _
          (show projC σ' s x = some c by simp [projC, hx, hc])]
      | none =>
        have hx' : projC σ' s x = none := by simp [projC, hx, hc]
        simp only [hGc, hx, hc, StateT.run_mk, roImpl, roStep_run_fresh _ _ hx', map_bind,
          map_pure, Prod.map, id]
        rw [map_eq_bind_pure_comp]
        refine bind_congr fun v => ?_
        simp only [Function.comp, projC_update σ' s x v hx (Or.inl hc)]

theorem hFc_proj (σ' : Cache H Chal) (t : (unifSpec + (H →ₒ Chal)).Domain)
    (s : Cache H Chal × Bool) :
    Prod.map id Prod.fst <$> (hFc σ' t).run s = (roImpl t).run s.1 := by
  rcases t with n | x
  · simp [hFc, roImpl]
  · cases hx : s.1 x with
    | some v => simp [hFc, hx, roImpl, Derived.roStep_run_cached _ _ hx]
    | none =>
      simp only [hFc, hx, StateT.run_mk, roImpl, roStep_run_fresh _ _ hx, map_bind, map_pure]
      rw [map_eq_bind_pure_comp]
      rfl

theorem hGc_absorb (σ' : Cache H Chal) (t : (unifSpec + (H →ₒ Chal)).Domain)
    (s : Cache H Chal × Bool) (hb : s.2 = true) :
    ∀ z ∈ support ((hGc σ' t).run s), z.2.2 = true := by
  intro z hz
  rcases t with n | x
  · simp only [hGc, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨a, -, rfl⟩ := hz; exact hb
  · cases hx : s.1 x with
    | some v =>
      simp only [hGc, StateT.run_mk, hx, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact hb
    | none =>
      cases hc : σ' x with
      | some c =>
        simp only [hGc, StateT.run_mk, hx, hc, support_pure, Set.mem_singleton_iff] at hz
        subst hz; rfl
      | none =>
        simp only [hGc, StateT.run_mk, hx, hc, mem_support_bind_iff, support_pure,
          Set.mem_singleton_iff] at hz
        obtain ⟨v, -, rfl⟩ := hz; exact hb

theorem hFc_absorb (σ' : Cache H Chal) (t : (unifSpec + (H →ₒ Chal)).Domain)
    (s : Cache H Chal × Bool) (hb : s.2 = true) :
    ∀ z ∈ support ((hFc σ' t).run s), z.2.2 = true := by
  intro z hz
  rcases t with n | x
  · simp only [hFc, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨a, -, rfl⟩ := hz; exact hb
  · cases hx : s.1 x with
    | some v =>
      simp only [hFc, StateT.run_mk, hx, support_pure, Set.mem_singleton_iff] at hz
      subst hz; exact hb
    | none =>
      simp only [hFc, StateT.run_mk, hx, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
      obtain ⟨v, -, rfl⟩ := hz
      simp [hb]

theorem hGc_hFc_agree (σ' : Cache H Chal) (t : (unifSpec + (H →ₒ Chal)).Domain)
    (s : Cache H Chal × Bool) (_hb : ¬ s.2 = true)
    (p : (unifSpec + (H →ₒ Chal)).Range t × (Cache H Chal × Bool) → Prop) :
    Pr{let z ← (hGc σ' t).run s}[p z ∧ ¬ z.2.2 = true] =
      Pr{let z ← (hFc σ' t).run s}[p z ∧ ¬ z.2.2 = true] := by
  rcases t with n | x
  · rfl
  · cases hx : s.1 x with
    | some v => simp [hGc, hFc, hx]
    | none =>
      cases hc : σ' x with
      | some c => simp [hGc, hFc, hx, hc]
      | none => simp [hGc, hFc, hx, hc]

end Socket
