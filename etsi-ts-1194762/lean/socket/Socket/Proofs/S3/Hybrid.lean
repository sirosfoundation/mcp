-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.S3.One

/-!
# P2.5 (S3) One differing query

Two stateful handlers that differ only at the presentation query with counter `k`
(`tv_oneDiff`): if that step is within `ε` from every state whose size leaves room for one
presentation, the whole runs are within `ε`. The size of the state grows by at most one per
oracle query and by at most `Q_p` per presentation query; the counter counts the presentation
queries, so after the differing step the two handlers agree (`run_eq_after`).
-/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Socket

variable {ι : Type} {spec : OracleSpec ι} {S : Type}
  (impl₁ impl₂ : QueryImpl spec (StateT S ProbComp)) (pR pP : ι → Prop) [DecidablePred pR]
  [DecidablePred pP] (cnt : S → ℕ) (k : ℕ)

omit [DecidablePred pP] in
theorem run_eq_after
    (heq : ∀ t s, ¬ (pP t ∧ cnt s = k) → (impl₁ t).run s = (impl₂ t).run s)
    (hcnt : ∀ t s, ∀ z ∈ support ((impl₂ t).run s), cnt s ≤ cnt z.2) {α : Type} :
    ∀ (oa : OracleComp spec α) (s : S), k < cnt s →
      (simulateQ impl₁ oa).run s = (simulateQ impl₂ oa).run s := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a => intro s _; rfl
  | query_bind t f ih =>
    intro s hs
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [heq t s (fun h => by omega)]
    exact bind_congr_of_forall_mem_support _ fun z hz =>
      ih z.1 z.2 (lt_of_lt_of_le hs (hcnt t s z hz))

/-- **One differing query.** -/
theorem tv_oneDiff (Sz : S → ℕ → Prop) (Qp N : ℕ) (ε : ℝ≥0∞)
    (heq : ∀ t s, ¬ (pP t ∧ cnt s = k) → (impl₁ t).run s = (impl₂ t).run s)
    (hcnt : ∀ t s, ∀ z ∈ support ((impl₂ t).run s),
      cnt z.2 = cnt s + if pP t then 1 else 0)
    (hsize : ∀ t s n, Sz s n → ∀ z ∈ support ((impl₂ t).run s),
      Sz z.2 (n + if pR t then 1 else if pP t then Qp else 0))
    (hdiff : ∀ t s n, pP t → cnt s = k → Sz s n → n + Qp ≤ N →
      letI : MeasurableSpace (spec.Range t × S) := ⊤
      measureETVDist ((impl₁ t).run s) ((impl₂ t).run s) ≤ ε) {α : Type} :
    ∀ (oa : OracleComp spec α) (qr qq : ℕ) (s : S) (n : ℕ),
      IsQueryBoundP oa pR qr → IsQueryBoundP oa pP qq → Sz s n → n + qr + qq * Qp ≤ N →
      letI : MeasurableSpace (α × S) := ⊤
      measureETVDist ((simulateQ impl₁ oa).run s) ((simulateQ impl₂ oa).run s) ≤ ε := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro _ _ s _ _ _ _ _
    let : MeasurableSpace (α × S) := ⊤
    simp
  | query_bind t f ih =>
    intro qr qq s n hr hp hs hN
    let : MeasurableSpace (spec.Range t × S) := ⊤
    let : MeasurableSpace (α × S) := ⊤
    rw [isQueryBoundP_query_bind_iff] at hr hp
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    by_cases hd : pP t ∧ cnt s = k
    · have hq : 0 < qq := hp.1.resolve_left (not_not.mpr hd.1)
      refine (measureETVDist_bind_bind_le_add_lintegral _ _ _ _ Measurable.of_discrete
        Measurable.of_discrete (fun _ => 0) (ae_evalDist_of_forall_mem_support _
          fun z hz => ?_)).trans ?_
      · have e := run_eq_after impl₁ impl₂ pP cnt k heq
          (fun t s z hz => by rw [hcnt t s z hz]; omega) (f z.1) z.2
          (by rw [hcnt t s z hz, ite_eq_left hd.1, hd.2]; omega)
        rw [e, measureETVDist_self]
      · rw [lintegral_zero, add_zero]
        exact hdiff t s n hd.1 hd.2 hs (by nlinarith)
    · rw [heq t s hd]
      refine (measureETVDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete
        Measurable.of_discrete (fun _ => ε) (ae_evalDist_of_forall_mem_support _
          fun z hz => ?_)).trans ?_
      · have hz' := hsize t s n hs z hz
        by_cases hR : pR t
        · rw [ite_eq_left hR] at hz'
          have hqr : 0 < qr := hr.1.resolve_left (not_not.mpr hR)
          have h1 := hr.2 z.1; rw [ite_eq_left hR] at h1
          by_cases hP : pP t
          · have h2 := hp.2 z.1; rw [ite_eq_left hP] at h2
            have hqq : 0 < qq := hp.1.resolve_left (not_not.mpr hP)
            exact ih z.1 (qr - 1) (qq - 1) z.2 (n + 1) h1 h2 hz' (by
              have : (qq - 1) * Qp + Qp = qq * Qp := by
                rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hqq]
              omega)
          · have h2 := hp.2 z.1; rw [ite_eq_right hP] at h2
            exact ih z.1 (qr - 1) qq z.2 (n + 1) h1 h2 hz' (by omega)
        · rw [ite_eq_right hR] at hz'
          have h1 := hr.2 z.1; rw [ite_eq_right hR] at h1
          by_cases hP : pP t
          · rw [ite_eq_left hP] at hz'
            have h2 := hp.2 z.1; rw [ite_eq_left hP] at h2
            have hqq : 0 < qq := hp.1.resolve_left (not_not.mpr hP)
            exact ih z.1 qr (qq - 1) z.2 (n + Qp) h1 h2 hz' (by
              have : (qq - 1) * Qp + Qp = qq * Qp := by
                rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hqq]
              omega)
          · rw [ite_eq_right hP] at hz'
            have h2 := hp.2 z.1; rw [ite_eq_right hP] at h2
            exact ih z.1 qr qq z.2 (n + 0) h1 h2 hz' (by omega)
      · rw [lintegral_const]
        exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)

end Socket
