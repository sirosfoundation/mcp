-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.S3.Step

/-!
# P2.8 (S3) Unlinkability, oracle form; (S3_T) with one prover per proof

**`s3Tree : s3TreeStatement h Adm priv Qp`**, for an honest presentation with one prover per proof
(`HonestT`; a tree plugin's multi-round prover is one proof). The adversary's first stage leaves a
cache with at most `q` points; its second stage is the hybrid `hyb 0` (left) against `hyb q_p`
(right), and the chain of `q_p` one-presentation steps gives `q_p · Σ_t b_t(2q + q_p·Q_p)`. The
advantage is at most the distance of the two games.

**`s3 : s3Statement h Adm priv Qp`** is the case of one prover per entry (`Honest.toT`): the games
are the same (`presImpl_toT`, `unlinkAdv_toT`).

Each proof's privacy hypothesis is used for the statements of the two admissible credentials, under
the key the adversary chose; no key is generated honestly.
-/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Socket

open Star

variable {m : ℕ} {PStmt PProof : Fin m → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [SampleableType Chal]

omit [DecidableEq Chal] in
theorem unlinkExp_eq (h : HonestT m PStmt PProof H Chal Out)
    (Adm : h.Req → h.Cred → h.Cred → Prop)
    (A : UnlAdv H Chal h.Req h.Cred Out) (b : Bool) :
    unlinkExpT h Adm A b = (simulateQ roImpl A.choose).run (fun _ => none) >>= fun z =>
      Prod.fst <$> (simulateQ (roImplWith (presImplT h Adm z.1.1 b)) (A.guess z.1.2)).run z.2 := by
  unfold unlinkExpT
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
/-- **(S3_T) Unlinkability, oracle form, one prover per proof.** -/
theorem s3Tree (h : HonestT m PStmt PProof H Chal Out)
    (Adm : h.Req → h.Cred → h.Cred → Prop)
    (priv : Fin m → PrivKind) (Qp : ℕ) : s3TreeStatement h Adm priv Qp := by
  intro hpriv hval hhid hQ A q qp hch hgR hgP
  let : MeasurableSpace Bool := ⊤
  let N := 2 * q + qp * Qp
  refine (absDiff_le_tv _ _).trans ?_
  rw [unlinkExp_eq, unlinkExp_eq]
  let : MeasurableSpace ((List (h.Cred × h.Cred) × A.St) × Cache H Chal) := ⊤
  refine (measureETVDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete
    Measurable.of_discrete (fun _ => qp * ∑ i, (priv i).bound N)
    (ae_evalDist_of_forall_mem_support _ fun z hz => ?_)).trans ?_
  · have hP : IsQueryBoundP (A.guess z.1.2) (· matches .inr _) qp :=
      (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hgP z.1.2)
    have hR : IsQueryBoundP (A.guess z.1.2) (· matches .inl (.inr _)) q :=
      (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hgR z.1.2)
    have hσ : CacheSize z.2 q := by
      have := roImpl_size A.choose q 0 (fun _ => none) hch ⟨[], le_rfl, fun _ hh => by
        simp at hh⟩ z hz
      simpa using this
    let : MeasurableSpace (Bool × Cache H Chal) := ⊤
    let : MeasurableSpace (Bool × (Cache H Chal × ℕ)) := ⊤
    have e0 := hyb_zero h Adm z.1.1 (A.guess z.1.2) (z.2, 0)
    have e1 := hyb_last h Adm z.1.1 qp (· matches .inr _) (fun t => by rcases t with _ | _ <;> simp)
      (A.guess z.1.2) qp (z.2, 0) hP (by simp)
    simp only at e0 e1
    rw [← e0, ← e1, Functor.map_map, Functor.map_map]
    refine (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans ?_
    exact tv_hyb_chain h Adm z.1.1 priv Qp hpriv hval hhid hQ N (A.guess z.1.2) q qp (z.2, 0) q
      hR hP hσ (by omega) qp
  · rw [lintegral_const]
    exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)

omit [DecidableEq Chal] in
theorem presImpl_toT {Stmt Proof Commit : Fin m → Type}
    {S : StarSetting m Stmt Proof Commit H Chal Out} (h : Honest S)
    (Adm : h.Req → h.Cred → h.Cred → Prop) (pairs : List (h.Cred × h.Cred)) (b : Bool) :
    presImpl h Adm pairs b = presImplT h.toT Adm pairs b := by
  funext q
  unfold presImpl presImplT Honest.toT
  dsimp only
  rcases pairs[q.2]? with _ | ⟨c₀, c₁⟩
  · rfl
  · rfl

omit [DecidableEq Chal] in
theorem unlinkAdv_toT {Stmt Proof Commit : Fin m → Type}
    {S : StarSetting m Stmt Proof Commit H Chal Out} (h : Honest S)
    (Adm : h.Req → h.Cred → h.Cred → Prop) (A : UnlAdv H Chal h.Req h.Cred Out) :
    unlinkAdv h Adm A = unlinkAdvT h.toT Adm A := by
  have e : ∀ b, unlinkExp h Adm A b = unlinkExpT h.toT Adm A b := fun b => by
    unfold unlinkExp unlinkExpT
    simp only [presImpl_toT]
    rfl
  unfold unlinkAdv unlinkAdvT
  simp only [e]

omit [DecidableEq Chal] in
/-- **(S3) Unlinkability, oracle form**: the case of one prover per entry (`Honest.toT`). -/
theorem s3 {Stmt Proof Commit : Fin m → Type} {S : StarSetting m Stmt Proof Commit H Chal Out}
    (h : Honest S) (Adm : h.Req → h.Cred → h.Cred → Prop) (priv : Fin m → PrivKind) (Qp : ℕ) :
    s3Statement h Adm priv Qp := by
  intro hpriv hval hhid hQ A q qp hch hgR hgP
  rw [unlinkAdv_toT]
  exact s3Tree h.toT Adm priv Qp hpriv hval hhid
    (fun req cred => (isQueryBoundP_congr_pred fun t => by rcases t with _ | _ <;> rfl).mp
      (hQ req cred)) A q qp
    ((isQueryBoundP_congr_pred fun t => by rcases t with _ | _ <;> rfl).mp hch)
    (fun st => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp
      (hgR st))
    (fun st => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp
      (hgP st))

end Socket
