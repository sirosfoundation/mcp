-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Derived.Inv
import Socket.Proofs.Priv.Perfect

/-!
# P1.32 The derived-challenge bridge: identical until bad

* `run_absorb`, `run_agree_off_bad` (generic): two stateful handlers that run the same
  computation from every state with an invariant and not bad, with an absorbing bad event and an
  invariant kept off bad, give runs that agree on every event off bad.
* `hA_eq_hB`: under `BInv` and off `bad`, `hA` and `hB` answer every query with the same
  computation; `hA_inv`: `hA` keeps `BInv` off `bad`.
-/

open OracleComp OracleSpec ENNReal

namespace Socket.Derived

section generic

variable {ι : Type} {spec : OracleSpec ι} {S : Type}

theorem run_absorb (impl : QueryImpl spec (StateT S ProbComp)) (bad : S → Prop)
    (habs : ∀ t s, bad s → ∀ z ∈ support ((impl t).run s), bad z.2) {α : Type} :
    ∀ (oa : OracleComp spec α) (s : S), bad s →
      ∀ z ∈ support ((simulateQ impl oa).run s), bad z.2 := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s hs z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    exact hz ▸ hs
  | query_bind t f ih =>
    intro s hs z hz
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    exact ih y.1 y.2 (habs t s hs y hy) z hz

/-- **Identical until bad.** -/
theorem run_agree_off_bad (impl₁ impl₂ : QueryImpl spec (StateT S ProbComp)) (bad Inv : S → Prop)
    (habs₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (habs₂ : ∀ t s, bad s → ∀ z ∈ support ((impl₂ t).run s), bad z.2)
    (heq : ∀ t s, Inv s → ¬ bad s → (impl₁ t).run s = (impl₂ t).run s)
    (hinv : ∀ t s, Inv s → ¬ bad s → ∀ z ∈ support ((impl₁ t).run s), ¬ bad z.2 → Inv z.2)
    {α : Type} : ∀ (oa : OracleComp spec α) (s : S), Inv s → ¬ bad s → ∀ p : α × S → Prop,
      Pr{let z ← (simulateQ impl₁ oa).run s}[p z ∧ ¬ bad z.2] =
        Pr{let z ← (simulateQ impl₂ oa).run s}[p z ∧ ¬ bad z.2] := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a => intro s _ _ p; rfl
  | query_bind t f ih =>
    intro s hI hb p
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    have e := heq t s hI hb
    rw [e, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
    refine tsum_congr fun z => ?_
    by_cases hz : z ∈ support ((impl₂ t).run s)
    · by_cases hbz : bad z.2
      · have h0 : ∀ (impl : QueryImpl spec (StateT S ProbComp)),
            (∀ t s, bad s → ∀ z ∈ support ((impl t).run s), bad z.2) →
            Pr{let y ← (simulateQ impl (f z.1)).run z.2}[p y ∧ ¬ bad y.2] = 0 := by
          intro impl habs
          exact (prEvent_eq_zero_iff _ _).2 fun y hy h =>
            h.2 (run_absorb impl bad habs _ _ hbz y hy)
        rw [h0 impl₁ habs₁, h0 impl₂ habs₂]
      · rw [ih z.1 z.2 (hinv t s hI hb z (e ▸ hz) hbz) hbz p]
    · have h0 : Pr{let y ← (impl₂ t).run s}[y = z] = 0 :=
        (prEvent_eq_zero_iff _ _).2 fun y hy h => hz (h ▸ hy)
      rw [h0, zero_mul, zero_mul]

end generic

variable {H Root I SubI : Type} [DecidableEq H] [DecidableEq Root] [DecidableEq I]
  [SampleableType Root] [SampleableType SubI] [Fintype I]

/-- **Off `bad` and under `BInv`, `hA` and `hB` are the same step.** -/
theorem hA_eq_hB (t : (TwoSpec H Root I SubI).Domain) (s : BState H Root I SubI) (hI : BInv s) :
    (hA t).run s = (hB t).run s := by
  rcases t with (n | h) | ⟨r, i⟩
  · rfl
  · cases hT : s.T h with
    | some rd =>
      obtain ⟨r, d⟩ := rd
      have hc : s.c₁ h = some r := by rw [hI.c₁_T, hT]; rfl
      simp only [hA, hB, StateT.run_mk, hc, hT]
    | none =>
      have hc : s.c₁ h = none := by rw [hI.c₁_T, hT]; rfl
      simp only [hA, hB, StateT.run_mk, hc, hT]
      show _ = (((·, ·) <$> ($ᵗ Root) <*> ($ᵗ (I → SubI))) >>= _)
      simp [seq_eq_bind_map, map_eq_bind_pure_comp, bind_assoc]
  · cases hs : s.s₁ r with
    | some d =>
      obtain ⟨h, hT⟩ := hI.s₁_T r d hs
      have hc := hI.T_c₂ h r d i hT
      simp only [hA, hB, StateT.run_mk, hc, hs]
    | none =>
      have h2 := hI.s₂_c₂ r i hs
      cases hv : s.s₂ (r, i) with
      | some v =>
        rw [hv] at h2
        simp only [hA, hB, StateT.run_mk, h2, hs, hv]
      | none =>
        rw [hv] at h2
        simp only [hA, hB, StateT.run_mk, h2, hs, hv, ite_true]

/-- **`hA` keeps `BInv` off `bad`.** -/
theorem hA_inv (t : (TwoSpec H Root I SubI).Domain) (s : BState H Root I SubI) (hI : BInv s)
    (z) (hz : z ∈ support ((hA t).run s)) (hb : ¬ z.2.bad = true) : BInv z.2 := by
  rcases t with (n | h) | ⟨r, i⟩
  · simp only [hA, StateT.run_lift, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨a, -, rfl⟩ := hz
    exact hI
  · cases hc : s.c₁ h with
    | some r =>
      simp only [hA, StateT.run_mk, hc, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      cases hT : s.T h with
      | none => rw [hI.c₁_T, hT] at hc; cases hc
      | some rd =>
        simp only
        rw [rec₁_self (hI.T_s₁ h rd.1 rd.2 hT)]
        exact hI
    | none =>
      have hT : s.T h = none := by
        have := hI.c₁_T h; rw [hc] at this
        cases hT : s.T h with
        | none => rfl
        | some rd => rw [hT] at this; cases this
      simp only [hA, StateT.run_mk, hc, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
      obtain ⟨r, -, d, -, rfl⟩ := hz
      have hr : r ∉ s.seen := by
        intro hm
        apply hb
        simp [BState.fresh, hm]
      exact binv_fresh hI hT hr d
  · cases hc : s.c₂ (r, i) with
    | some v =>
      simp only [hA, StateT.run_mk, hc, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      exact binv_see hI r
    | none =>
      simp only [hA, StateT.run_mk, hc, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at hz
      obtain ⟨v, -, rfl⟩ := hz
      exact binv_deriv hI hc v

end Socket.Derived
