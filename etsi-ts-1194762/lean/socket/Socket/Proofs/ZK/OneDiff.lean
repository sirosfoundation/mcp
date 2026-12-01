-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.ZK.Pres
import Socket.Proofs.S3.Hybrid

/-!
# P2.18 (S3′) One differing query, on the output only

As `tv_oneDiff`, but for the final output alone (`tv_oneDiff_out`): the differing step is compared
together with the rest of the run (`hdiff`, for every continuation within the bounds), since the
two states after it need not be close (a real presentation leaves the entries of aborted attempts in
the cache).
-/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Socket

variable {ι : Type} {spec : OracleSpec ι} {S : Type}
  (impl₁ impl₂ : QueryImpl spec (StateT S ProbComp)) (pR pP : ι → Prop) [DecidablePred pR]
  [DecidablePred pP] (cnt : S → ℕ) (k : ℕ)

/-- **One differing query, on the output only.** -/
theorem tv_oneDiff_out (Sz : S → ℕ → Prop) (Qp N : ℕ) (ε : ℝ≥0∞)
    (heq : ∀ t s, ¬ (pP t ∧ cnt s = k) → (impl₁ t).run s = (impl₂ t).run s)
    (hcnt₁ : ∀ t s, ∀ z ∈ support ((impl₁ t).run s), cnt z.2 = cnt s + if pP t then 1 else 0)
    (hcnt : ∀ t s, ∀ z ∈ support ((impl₂ t).run s), cnt z.2 = cnt s + if pP t then 1 else 0)
    (hsize : ∀ t s n, Sz s n → ∀ z ∈ support ((impl₂ t).run s),
      Sz z.2 (n + if pR t then 1 else if pP t then Qp else 0))
    (hdiff : ∀ t s n, pP t → cnt s = k → Sz s n →
      ∀ (f : spec.Range t → OracleComp spec Bool) (qr qq : ℕ),
      (∀ u, IsQueryBoundP (f u) pR qr) → (∀ u, IsQueryBoundP (f u) pP qq) →
      n + Qp + qr + qq * Qp ≤ N →
      letI : MeasurableSpace Bool := ⊤
      measureETVDist ((impl₁ t).run s >>= fun z => Prod.fst <$> (simulateQ impl₂ (f z.1)).run z.2)
        ((impl₂ t).run s >>= fun z => Prod.fst <$> (simulateQ impl₂ (f z.1)).run z.2) ≤ ε) :
    ∀ (oa : OracleComp spec Bool) (qr qq : ℕ) (s : S) (n : ℕ),
      IsQueryBoundP oa pR qr → IsQueryBoundP oa pP qq → Sz s n → n + qr + qq * Qp ≤ N →
      letI : MeasurableSpace Bool := ⊤
      measureETVDist (Prod.fst <$> (simulateQ impl₁ oa).run s)
        (Prod.fst <$> (simulateQ impl₂ oa).run s) ≤ ε := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro _ _ s _ _ _ _ _
    let : MeasurableSpace Bool := ⊤
    simp
  | query_bind t f ih =>
    intro qr qq s n hr hp hs hN
    let : MeasurableSpace Bool := ⊤
    rw [isQueryBoundP_query_bind_iff] at hr hp
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    by_cases hd : pP t ∧ cnt s = k
    · have hq : 0 < qq := hp.1.resolve_left (not_not.mpr hd.1)
      have e : ((impl₁ t).run s >>= fun z => Prod.fst <$> (simulateQ impl₁ (f z.1)).run z.2) =
          ((impl₁ t).run s >>= fun z => Prod.fst <$> (simulateQ impl₂ (f z.1)).run z.2) :=
        bind_congr_of_forall_mem_support _ fun z hz => by
          rw [run_eq_after impl₁ impl₂ pP cnt k heq
            (fun t s z hz => by rw [hcnt t s z hz]; omega) (f z.1) z.2
            (by rw [hcnt₁ t s z hz, ite_eq_left hd.1, hd.2]; omega)]
      rw [e]
      refine hdiff t s n hd.1 hd.2 hs f qr (qq - 1) (fun u => (hr.2 u).mono (by split_ifs <;> omega))
        (fun u => by simpa [hd.1] using hp.2 u) ?_
      have : (qq - 1) * Qp + Qp = qq * Qp := by
        rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hq]
      omega
    · rw [heq t s hd]
      refine tv_bind_same_le _ _ _ _ fun z hz => ?_
      have hz' := hsize t s n hs z hz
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

end Socket
