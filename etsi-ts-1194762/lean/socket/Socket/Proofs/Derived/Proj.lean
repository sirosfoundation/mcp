-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Derived.Agree
import Socket.Proofs.Priv.Attempt

/-!
# P1.34 The derived-challenge bridge: the coupled worlds project to the two forms

* `hA_proj`: `hA` with the one-answer form's records forgotten is `twoImplE` (the annex's form
  with eager derivations);
* `compImpl`: the translation followed by the tuple oracle as one stateful handler
  (`compImpl_bridge`, for VCV-io's `simulateQ_StateT_StateT_compose`);
* `hB_proj`: `hB` with the annex's caches forgotten is `compImpl`.
-/

open OracleComp OracleSpec

namespace Socket.Derived

variable {H Root I SubI : Type} [DecidableEq H] [DecidableEq Root] [DecidableEq I]
  [SampleableType Root] [SampleableType SubI] [Fintype I]

/-- The annex's state of the joint state. -/
def projA (s : BState H Root I SubI) : Cache H Root × Cache (Root × I) SubI := (s.c₁, s.c₂)

/-- The one-answer form's state of the joint state. -/
def projB (s : BState H Root I SubI) :
    (Cache Root (I → SubI) × Cache (Root × I) SubI) × Cache H (Root × (I → SubI)) :=
  ((s.s₁, s.s₂), s.T)

omit [DecidableEq Root] [DecidableEq I] [SampleableType Root] [Fintype I] in
theorem roStep_run_cached {K V : Type} [DecidableEq K] [SampleableType V] (k : K)
    (σ : Cache K V) {v : V} (h : σ k = some v) : (roStep k).run σ = pure (v, σ) := by
  simp [roStep, StateT.run_bind, StateT.run_get, h]

theorem hA_proj (t : (TwoSpec H Root I SubI).Domain) (s : BState H Root I SubI) :
    Prod.map id projA <$> (hA t).run s = (twoImplE t).run (projA s) := by
  rcases t with (n | h) | ⟨r, i⟩
  · simp [hA, twoImplE, projA]
  · cases hc : s.c₁ h with
    | some r =>
      simp only [hA, twoImplE, StateT.run_mk, projA, hc, map_pure, Prod.map]
      cases s.T h <;> rfl
    | none =>
      simp [hA, twoImplE, projA, hc, BState.fresh]
  · cases hc : s.c₂ (r, i) with
    | some v =>
      simp only [hA, twoImplE, StateT.run_mk, projA, hc, map_pure, roStep_run_cached _ _ hc,
        pure_bind]
      rfl
    | none =>
      simp only [hA, twoImplE, StateT.run_mk, projA, hc, roStep_run_fresh _ _ hc, map_bind,
        map_pure, bind_map_left]
      rfl

variable [Inhabited SubI]

/-- The translation followed by the tuple oracle, as one stateful handler. -/
noncomputable def compImpl : QueryImpl (TwoSpec H Root I SubI)
    (StateT ((Cache Root (I → SubI) × Cache (Root × I) SubI) × Cache H (Root × (I → SubI)))
      ProbComp) :=
  fun t => StateT.mk fun sc => (fun r => (r.1.1, (r.1.2, r.2))) <$>
    (simulateQ roImpl ((translateImpl t).run sc.1)).run sc.2

theorem compImpl_bridge (t : (TwoSpec H Root I SubI).Domain)
    (st : Cache Root (I → SubI) × Cache (Root × I) SubI) (c : Cache H (Root × (I → SubI))) :
    (simulateQ roImpl ((translateImpl t).run st)).run c =
      (fun r => ((r.1, r.2.1), r.2.2)) <$> (compImpl t).run (st, c) := by
  simp [compImpl, Functor.map_map]

omit [DecidableEq H] [SampleableType Root] [Fintype I] in
theorem translateImpl_run_coin (n : ℕ) (st : Cache Root (I → SubI) × Cache (Root × I) SubI) :
    (translateImpl (H := H) (.inl (.inl n))).run st =
      liftM ((TupleSpec H Root I SubI).query (.inl n)) >>= fun a => pure (a, st) := rfl

omit [DecidableEq H] [SampleableType Root] [Fintype I] in
theorem translateImpl_run_root (h : H) (st : Cache Root (I → SubI) × Cache (Root × I) SubI) :
    (translateImpl (.inl (.inr h))).run st =
      liftM ((TupleSpec H Root I SubI).query (.inr h)) >>= fun rd =>
        pure (rd.1, (Function.update st.1 rd.1 (some rd.2), st.2)) := rfl

omit [DecidableEq H] [SampleableType Root] [Fintype I] in
theorem translateImpl_run_deriv (r : Root) (i : I)
    (st : Cache Root (I → SubI) × Cache (Root × I) SubI) :
    (translateImpl (H := H) (.inr (r, i))).run st = match st.1 r with
      | some d => pure (d i, st)
      | none => match st.2 (r, i) with
        | some v => pure (v, st)
        | none => liftComp ($ᵗ SubI) (TupleSpec H Root I SubI) >>= fun v =>
            pure (v, (st.1, Function.update st.2 (r, i) (some v))) := rfl

theorem hB_proj (t : (TwoSpec H Root I SubI).Domain) (s : BState H Root I SubI) :
    Prod.map id projB <$> (hB t).run s = (compImpl t).run (projB s) := by
  rcases t with (n | h) | ⟨r, i⟩
  · simp only [hB, compImpl, projB, StateT.run_mk, StateT.run_lift, translateImpl_run_coin,
      simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure]
    simp [roImpl]
    rfl
  · cases hT : s.T h with
    | some rd =>
      simp only [hB, compImpl, projB, StateT.run_mk, translateImpl_run_root, hT, simulateQ_bind,
        simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure]
      simp [roImpl, roStep_run_cached _ _ hT, BState.rec₁]
      rfl
    | none =>
      simp only [hB, compImpl, projB, StateT.run_mk, translateImpl_run_root, hT, simulateQ_bind,
        simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure]
      simp [roImpl, roStep_run_fresh _ _ hT, BState.fresh, map_eq_bind_pure_comp]
      rfl
  · cases hs : s.s₁ r with
    | some d =>
      simp only [hB, compImpl, StateT.run_mk]
      rw [translateImpl_run_deriv]
      simp [projB, hs, BState.see]
    | none =>
      cases hv : s.s₂ (r, i) with
      | some v =>
        simp only [hB, compImpl, StateT.run_mk]
        rw [translateImpl_run_deriv]
        simp [projB, hs, hv, BState.see]
      | none =>
        simp only [hB, compImpl, StateT.run_mk]
        rw [translateImpl_run_deriv]
        simp only [projB, hs, hv,
          simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, roImpl_liftComp,
          bind_map_left, map_bind, map_pure]
        rfl

end Socket.Derived
