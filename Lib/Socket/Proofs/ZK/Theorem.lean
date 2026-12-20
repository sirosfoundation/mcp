-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.ZK.Step
import Socket.Proofs.S3.Theorem

/-!
# P2.21 (S3′) Simulation zero knowledge with an honest issuer: the theorem

**`s3Prime`** proves `s3PrimeStatement`: for each key, the real game is `zhyb 0` and the simulated
game `zhyb q_p` (`zhyb_after`, `zhyb_last`); the chain of `q_p` hybrid steps from the empty cache
(`tv_zhyb_chain`, with `N = q + q_p·Q_p`) bounds the distance of the outputs, and the advantage is
at most that distance (`absDiff_le_tv`). The simulator's own predictability is not needed: the
simulated proofs program the oracle as the forgetting attempts record it.
-/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Socket

open Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
  {S : StarSetting m Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [SampleableType Chal]
variable {h : Honest S}

omit [DecidableEq Chal] in
theorem zkExp_eq (Z : ZKSetup h) (A : ZKAdv H Chal Z.PK h.Req Z.Data Out) (b : Bool) :
    Z.zkExp A b = Z.keyGen >>= fun k =>
      Prod.fst <$> (simulateQ (roImplWith (Z.zkImpl k b)) (A.run (Z.pk k))).run (fun _ => none) := by
  unfold ZKSetup.zkExp
  refine bind_congr fun k => ?_
  rw [map_eq_bind_pure_comp]
  rfl

omit [DecidableEq Chal] in
/-- **(S3′) Simulation zero knowledge using honest first-message predictability.** -/
theorem s3Prime_noSimPredict (Z : ZKSetup h) (ζ β : Fin m → ℝ≥0∞) (Qp : ℕ)
    (hprov : ∀ i, h.prover i = (Z.ep i).prove (S.hashIn i))
    (hrel : ∀ i s w, h.rel i s w ↔ Z.relB i s w = true)
    (hzk : ∀ i k d req, Z.Adm req d → ∀ cred ∈ support (Z.issue k d), ∀ o ∈ support (h.sampleOpn cred),
      letI : MeasurableSpace (Option (Commit i × Chal × Z.Resp i)) := ⊤
      measureETVDist ((Z.ep i).ids.honestExecution (h.stmt i (h.pub req cred o)) (h.wit i cred o))
        (Z.sim i k (h.stmt i (h.pub req cred o))) ≤ ζ i)
    (hcp : ∀ i, CommitPredictable (Z.ep i) (β i))
    (hpub : ∀ k req d, Z.Adm req d → (do
      let cred ← Z.issue k d
      let o ← h.sampleOpn cred
      pure (h.pub req cred o)) =ᵈ Z.simPub k req (Z.pubIn req d))
    (hval : ∀ k req d, Z.Adm req d → ∀ cred ∈ support (Z.issue k d), h.Valid req cred)
    (hQ : ∀ req cred, IsQueryBoundP (h.present req cred) (· matches .inr _) Qp)
    (A : ZKAdv H Chal Z.PK h.Req Z.Data Out) (q qp : ℕ)
    (hR : ∀ pk, IsQueryBoundP (A.run pk) (· matches .inl (.inr _)) q)
    (hP : ∀ pk, IsQueryBoundP (A.run pk) (· matches .inr _) qp) :
    (Pr{let b ← Z.zkExp A false}[b = true] - Pr{let b ← Z.zkExp A true}[b = true]) +
      (Pr{let b ← Z.zkExp A true}[b = true] - Pr{let b ← Z.zkExp A false}[b = true]) ≤
      qp * ∑ i, ((Z.ep i).tries : ℝ≥0∞) * (ζ i + (q + qp * Qp) * β i) := by
  let : MeasurableSpace Bool := ⊤
  let N := q + qp * Qp
  refine (absDiff_le_tv _ _).trans ?_
  rw [zkExp_eq, zkExp_eq]
  refine (tv_bind_same_le _ _ _ (qp * ∑ i, ((Z.ep i).tries : ℝ≥0∞) * (ζ i + N * β i))
    fun k _ => ?_).trans (le_of_eq ?_)
  · have e0 := zhyb_after Z k 0 (A.run (Z.pk k)) ((fun _ => none), 0) le_rfl
    have e1 := zhyb_last Z k qp (A.run (Z.pk k)) qp ((fun _ => none), 0) (hP _) (by simp)
    simp only at e0 e1
    rw [← e0, ← e1, Functor.map_map, Functor.map_map]
    exact tv_zhyb_chain Z ζ β Qp hprov hrel hzk hcp hpub hval hQ k N (A.run (Z.pk k)) q qp
      ((fun _ => none), 0) 0 (hR _) (hP _) ⟨[], le_rfl, fun _ hh => by simp at hh⟩
      (by omega) qp
  · simp only [N]
    push_cast
    rfl

omit [DecidableEq Chal] in
/-- **(S3′) Simulation zero knowledge with an honest issuer.** -/
theorem s3Prime (Z : ZKSetup h) (ζ β : Fin m → ℝ≥0∞) (Qp : ℕ) : s3PrimeStatement Z ζ β Qp := by
  intro hprov hrel hzk hcp _ hpub hval hQ A q qp hR hP
  exact s3Prime_noSimPredict Z ζ β Qp hprov hrel hzk hcp hpub hval hQ A q qp hR hP

end Socket
