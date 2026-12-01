-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.ZKT.Step
import Socket.Proofs.S3.Theorem

/-!
# P3.22 (S3′_T) Simulation zero knowledge with multi-round provers: the theorem

**`s3PrimeTree`** proves `s3PrimeTreeStatement`: for each key, the real game is `zhybT 0` and the
simulated game `zhybT q_p` (`zhybT_after`, `zhybT_last`); the chain of `q_p` hybrid steps from the
empty cache (`tv_zhybT_chain`, with `N = q + q_p·Q_p`) bounds the distance of the outputs, and the
advantage is at most that distance (`absDiff_le_tv`). Each step replaces one presentation's proofs
one by one (`zkPresT_tv`); for a proof, each real attempt is first made forgetting (the round
inputs are fresh unless cached, joint injectivity and `RoundPredictable`; the entries of an
aborted attempt are hidden, `hidden_cache`), then simulated (`ζ`).
-/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Socket

variable {np : ℕ} {PStmt PProof : Fin np → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [SampleableType Chal]
variable {h : HonestT np PStmt PProof H Chal Out}

omit [DecidableEq Chal] in
theorem zkExpT_eq (Z : ZKSetupT h) (A : ZKAdv H Chal Z.PK h.Req Z.Data Out) (b : Bool) :
    Z.zkExp A b = Z.keyGen >>= fun k =>
      Prod.fst <$> (simulateQ (roImplWith (Z.zkImpl k b)) (A.run (Z.pk k))).run (fun _ => none) := by
  unfold ZKSetupT.zkExp
  refine bind_congr fun k => ?_
  rw [map_eq_bind_pure_comp]
  rfl

omit [DecidableEq Chal] in
/-- **(S3′_T) Simulation zero knowledge with multi-round provers.** -/
theorem s3PrimeTree (Z : ZKSetupT h) (ζ : Fin np → ℝ≥0∞) (β : (t : Fin np) → Fin (Z.μ t) → ℝ≥0∞)
    (Qp : ℕ) : s3PrimeTreeStatement Z ζ β Qp := by
  intro hprov hrel hinj hzk hrp hpub hval hQ A q qp hR hP
  let : MeasurableSpace Bool := ⊤
  let N := q + qp * Qp
  refine (absDiff_le_tv _ _).trans ?_
  rw [zkExpT_eq, zkExpT_eq]
  refine (tv_bind_same_le _ _ _ (qp * ∑ t, ((Z.rp t).tries : ℝ≥0∞) * (ζ t + N * ∑ r, β t r))
    fun k _ => ?_).trans (le_of_eq ?_)
  · have e0 := zhybT_after Z k 0 (A.run (Z.pk k)) ((fun _ => none), 0) le_rfl
    have e1 := zhybT_last Z k qp (A.run (Z.pk k)) qp ((fun _ => none), 0) (hP _) (by simp)
    simp only at e0 e1
    rw [← e0, ← e1, Functor.map_map, Functor.map_map]
    exact tv_zhybT_chain Z ζ β Qp hprov hrel hinj hzk hrp hpub hval hQ k N (A.run (Z.pk k)) q qp
      ((fun _ => none), 0) 0 (hR _) (hP _) ⟨[], le_rfl, fun _ hh => by simp at hh⟩
      (by omega) qp
  · simp only [N]
    push_cast
    rfl

end Socket
