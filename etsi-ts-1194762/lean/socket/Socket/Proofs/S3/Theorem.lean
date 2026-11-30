-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.S3.Step

/-!
# P2.8 (S3) Unlinkability, oracle form

**`s3 : s3Statement h Adm priv Qp`.** The adversary's first stage leaves a cache with at most `q`
points; its second stage is the hybrid `hyb 0` (left) against `hyb q_p` (right), and the chain of
`q_p` one-presentation steps gives `q_p · Σ_i b_i(2q + q_p·Q_p)`. The advantage is at most the
distance of the two games.

Each proof's privacy hypothesis is used for the statements of the two admissible credentials, under
the key the adversary chose; no key is generated honestly.
-/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Socket

open Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
  {S : StarSetting m Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [SampleableType Chal]

omit [DecidableEq Chal] in
theorem unlinkExp_eq (h : Honest S) (Adm : h.Req → h.Cred → h.Cred → Prop)
    (A : UnlAdv H Chal h.Req h.Cred Out) (b : Bool) :
    unlinkExp h Adm A b = (simulateQ roImpl A.choose).run (fun _ => none) >>= fun z =>
      Prod.fst <$> (simulateQ (roImplWith (presImpl h Adm z.1.1 b)) (A.guess z.1.2)).run z.2 := by
  unfold unlinkExp
  refine bind_congr fun z => ?_
  obtain ⟨⟨pairs, st⟩, σ⟩ := z
  rw [map_eq_bind_pure_comp]
  rfl

theorem absDiff_le_tv (mx my : ProbComp Bool) :
    letI : MeasurableSpace Bool := ⊤
    ENNReal.absDiff (Pr{let b ← mx}[b = true]) (Pr{let b ← my}[b = true]) ≤
      measureETVDist mx my := by
  let : MeasurableSpace Bool := ⊤
  have hb : ∀ mz : ProbComp Bool, Pr{let b ← mz}[b = true] = 𝒟[mz] {true} := by
    intro mz
    rw [prEvent_eq_evalDist_of_discrete]
    congr 1
  rw [hb, hb]
  exact measure_absDiff_apply_le_measureETVDist _ _ MeasurableSet.of_discrete

omit [DecidableEq Chal] in
/-- **(S3) Unlinkability, oracle form.** -/
theorem s3 (h : Honest S) (Adm : h.Req → h.Cred → h.Cred → Prop) (priv : Fin m → PrivKind)
    (Qp : ℕ) : s3Statement h Adm priv Qp := by
  intro hpriv hval hhid hQ A q qp hch hgR hgP
  let : MeasurableSpace Bool := ⊤
  let N := 2 * q + qp * Qp
  refine (absDiff_le_tv _ _).trans ?_
  rw [unlinkExp_eq, unlinkExp_eq]
  let : MeasurableSpace ((List (h.Cred × h.Cred) × A.St) × Cache H Chal) := ⊤
  refine (measureETVDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete
    Measurable.of_discrete (fun _ => qp * ∑ i, (priv i).bound N)
    (ae_evalDist_of_forall_mem_support _ fun z hz => ?_)).trans ?_
  · have hσ : CacheSize z.2 q := by
      have := roImpl_size A.choose q 0 (fun _ => none) hch ⟨[], le_rfl, fun _ hh => by
        simp at hh⟩ z hz
      simpa using this
    let : MeasurableSpace (Bool × Cache H Chal) := ⊤
    let : MeasurableSpace (Bool × (Cache H Chal × ℕ)) := ⊤
    have e0 := hyb_zero h Adm z.1.1 (A.guess z.1.2) (z.2, 0)
    have e1 := hyb_last h Adm z.1.1 qp (· matches .inr _) (fun t => by rcases t with _ | _ <;> simp)
      (A.guess z.1.2) qp (z.2, 0) (hgP z.1.2) (by simp)
    simp only at e0 e1
    rw [← e0, ← e1, Functor.map_map, Functor.map_map]
    refine (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans ?_
    exact tv_hyb_chain h Adm z.1.1 priv Qp hpriv hval hhid hQ N (A.guess z.1.2) q qp (z.2, 0) q
      (hgR z.1.2) (hgP z.1.2) hσ (by omega) qp
  · rw [lintegral_const]
    exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)

end Socket
