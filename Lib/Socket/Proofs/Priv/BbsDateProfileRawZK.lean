-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.BbsDateProfileZK
import Socket.Proofs.Priv.BbsDateResampling
import Socket.Proofs.Priv.BeforeChallengeTV
import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad

/-! # SOCK-4 with the real pre-challenge rejection under uniform scalar draws -/

open OracleComp OracleSpec ENNReal MeasureTheory
open OracleComp.ProgramLogic.Relational

namespace Socket.BbsDate

variable {F G G₂ : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  {u n : ℕ} [SampleableType F] [SampleableType (Nonzero F)] [SampleableType (Nonzero G)]

/-- The probability that the two original full-field draws fail the initial nonzero check. -/
noncomputable def preFailure (F : Type) [Field F] [SampleableType F] : ℝ≥0∞ :=
  Pr{let b ← preCheck (F := F)}[b = false]

omit [SampleableType (Nonzero F)] in
/-- The nonzero check fails with probability at most two uniform zero-scalar draws. -/
theorem preFailure_le :
    preFailure F ≤ 2 * (Nat.card F : ℝ≥0∞)⁻¹ := by
  classical
  unfold preFailure preCheck
  rw [prEvent_map]
  rw [prEvent_congr _ _ (fun x : F × F => x.1 = 0 ∨ x.2 = 0) fun x => by
    by_cases h₁ : x.1 = 0 <;> by_cases h₂ : x.2 = 0 <;> simp [Ready, h₁, h₂]]
  have h₁ : Pr{let x ← $ᵗ (F × F)}[x.1 = 0] = (Nat.card F : ℝ≥0∞)⁻¹ :=
    (SampleableType.prEvent_uniformSample_fst (β := F) (· = (0 : F))).trans
      (SampleableType.prEvent_uniformSample_eq_singleton_natCard 0)
  have h₂ : Pr{let x ← $ᵗ (F × F)}[x.2 = 0] = (Nat.card F : ℝ≥0∞)⁻¹ :=
    (SampleableType.prEvent_uniformSample_equiv (Equiv.prodComm F F) (fun x => x.2 = 0)).symm.trans h₁
  refine (prEvent_or_le ($ᵗ (F × F)) (fun x => x.1 = 0) (fun x => x.2 = 0)).trans ?_
  rw [h₁, h₂, two_mul]

omit [SampleableType (Nonzero G)] in

theorem rawProve_tv {H : Type} [DecidableEq H]
    (hashIn : Statement F G G₂ u → First G → H) (s : Statement F G G₂ u) (w : Witness F G u)
    (σ : Cache H F) :
    letI : MeasurableSpace (Option (Proof F G u) × Cache H F) := ⊤
    measureETVDist ((simulateQ roImpl (rawProve hashIn s w)).run σ)
      ((simulateQ roImpl (entry.prove hashIn s w)).run σ) ≤ 4 * preFailure F := by
  let : MeasurableSpace (Option (Proof F G u) × Cache H F) := ⊤
  unfold rawProve EntryProver.prove
  rw [measureETVDist_congr (fsRunPrepared_congr entry hashIn s w (rawPrepare_eq_gate s w) _ σ)
    EvalDistEq.rfl]
  exact fsRunPrepared_gate_tv entry (preCheck (F := F)) hashIn s w 4 σ

namespace Profile

variable [DecidableEq G] [SampleableType G] [DecidableEq F] [DecidableEq (Address F G G₂ u n)]

/-- The real holder uses the pre-challenge failure and keeps the accepted-opening law. -/
noncomputable abbrev honestRaw (P : Parameters F G G₂ u n) : Honest (setting P) :=
  { honest P with
    prover := Fin.cases (motive := fun i =>
      Prover (Address F G G₂ u n) F (Stmts F G G₂ u n i) (Witnesses F G u n i) (Proofs F G u n i))
      (rawProve (hashIn 0)) (fun j => (entryAt j.succ).prove (hashIn j.succ)) }

omit [SampleableType G] [DecidableEq F] in
theorem presentRaw_tv (P : Parameters F G G₂ u n) (req : Unit) (cred : Credential F G u n)
    (σ : Cache (Address F G G₂ u n) F) :
    letI : MeasurableSpace (Option (Output F G u n) × Cache (Address F G G₂ u n) F) := ⊤
    measureETVDist ((simulateQ roImpl ((honestRaw P).present req cred)).run σ)
      ((simulateQ roImpl ((honest P).present req cred)).run σ) ≤ 4 * preFailure F := by
  let : MeasurableSpace (Option (Output F G u n) × Cache (Address F G G₂ u n) F) := ⊤
  let : MeasurableSpace (Option (Proofs F G u n 0) × Cache (Address F G G₂ u n) F) := ⊤
  simp only [Honest.present, seqDep, bind_assoc, pure_bind, simulateQ_bind, StateT.run_bind,
    roImpl_liftComp, bind_map_left, simulateQ_pure, StateT.run_pure]
  refine tv_bind_discrete_le _ _ _ _ fun o => ?_
  refine (measureETVDist_bind_le _ _ _ Measurable.of_discrete).trans ?_
  exact rawProve_tv (hashIn 0) _ _ σ

/-- The raw real presentation oracle differs only in the BBS retry body. -/
noncomputable def rawImpl (P : Parameters F G G₂ u n) {Data : Type}
    (issue : IssuerKey P → Data → ProbComp (Credential F G u n)) (adm : Data → Prop)
    (k : IssuerKey P) :
    QueryImpl ((Unit × Data) →ₒ Option (Output F G u n))
      (StateT (Cache (Address F G G₂ u n) F) ProbComp) := by
  classical
  exact fun q => if adm q.2 then do
    let cred ← StateT.lift (issue k q.2)
    simulateQ roImpl ((honestRaw P).present q.1 cred)
  else pure none

/-- The raw real experiment with the same classical random oracle and adversary. -/
noncomputable def zkExpRaw (P : Parameters F G G₂ u n) {Data : Type}
    (keyGen : ProbComp (IssuerKey P)) (issue : IssuerKey P → Data → ProbComp (Credential F G u n))
    (adm : Data → Prop) (A : ZKAdv (Address F G G₂ u n) F G₂ Unit Data (Output F G u n)) :
    ProbComp Bool :=
  keyGen >>= fun k => Prod.fst <$> (simulateQ (roImplWith (rawImpl P issue adm k))
    (A.run P.core.pk)).run (fun _ => none)

omit [DecidableEq F] in

private theorem zkExpRaw_tv (P : Parameters F G G₂ u n) {Data : Type}
    (keyGen : ProbComp (IssuerKey P)) (issue : IssuerKey P → Data → ProbComp (Credential F G u n))
    (adm : Data → Prop) (A : ZKAdv (Address F G G₂ u n) F G₂ Unit Data (Output F G u n))
    (qp : ℕ) (hP : ∀ pk, IsQueryBoundP (A.run pk) (· matches .inr _) qp) :
    letI : MeasurableSpace Bool := ⊤
    measureETVDist (zkExpRaw P keyGen issue adm A) ((zkSetup P keyGen issue adm).zkExp A false) ≤
      qp * (4 * preFailure F) := by
  let : MeasurableSpace Bool := ⊤
  let : MeasurableSpace (Bool × Cache (Address F G G₂ u n) F) := ⊤
  let Z := zkSetup P keyGen issue adm
  rw [zkExp_eq Z A false]
  unfold zkExpRaw
  refine tv_bind_discrete_le _ _ _ _ fun k => ?_
  refine (measureETVDist_map_le _ _ Prod.fst Measurable.of_discrete).trans ?_
  refine measureETVDist_simulateQ_run_le_queryBoundP_mul
    (roImplWith (rawImpl P issue adm k)) (roImplWith (Z.zkImpl k false))
    (· matches .inr _) (fun t ht σ => ?_) (fun t ht σ => ?_)
    (A.run P.core.pk) (hP _) (fun _ => none)
  · rcases t with _ | q
    · contradiction
    · let : MeasurableSpace (((Unit × Data) →ₒ Option (Output F G u n)).Range q ×
          Cache (Address F G G₂ u n) F) := ⊤
      change measureETVDist ((rawImpl P issue adm k q).run σ) ((Z.zkImpl k false q).run σ) ≤ _
      by_cases ha : adm q.2
      · simp only [rawImpl, ZKSetup.zkImpl, Z, zkSetup, ha, ite_true, Bool.false_eq_true, ite_false,
          StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
        exact tv_bind_discrete_le _ _ _ _ fun cred => presentRaw_tv P q.1 cred σ
      · simp [rawImpl, ZKSetup.zkImpl, Z, zkSetup, ha, measureETVDist_self]
  · rcases t with _ | _
    · rfl
    · exact (ht rfl).elim

omit [DecidableEq F] in

/-- **SOCK-4** for the raw four-attempt BBS and date-range profile, against the joint programmed
simulator. Only the pre-challenge failure and the two first-message predictability costs
remain in the ideal-uniform model. -/
theorem s3Prime_raw (P : Parameters F G G₂ u n) {Data : Type}
    (keyGen : ProbComp (IssuerKey P)) (issue : IssuerKey P → Data → ProbComp (Credential F G u n))
    (adm : Data → Prop)
    (hIssue : ∀ k d, adm d → ∀ cred ∈ support (issue k d), ValidCredential P cred)
    (A : ZKAdv (Address F G G₂ u n) F G₂ Unit Data (Output F G u n)) (q qp : ℕ)
    (hR : ∀ pk, IsQueryBoundP (A.run pk) (· matches .inl (.inr _)) q)
    (hP : ∀ pk, IsQueryBoundP (A.run pk) (· matches .inr _) qp) :
    let Z := zkSetup P keyGen issue adm
    ENNReal.absDiff (Pr{let b ← zkExpRaw P keyGen issue adm A}[b = true])
      (Pr{let b ← Z.zkExp A true}[b = true]) ≤
      qp * (4 * preFailure F) + qp *
        ∑ i, ((entryAt (F := F) (G := G) (G₂ := G₂) (u := u) (n := n) i).tries : ℝ≥0∞) *
          ((q + qp * 5) * predict F i) := by
  let Z := zkSetup P keyGen issue adm
  refine (ENNReal.absDiff_triangle _
    (Pr{let b ← Z.zkExp A false}[b = true]) _).trans (add_le_add ?_ ?_)
  · exact (absDiff_le_tv _ _).trans (zkExpRaw_tv P keyGen issue adm A qp hP)
  · exact s3Prime_conditioned P keyGen issue adm hIssue A q qp hR hP

end Profile
end Socket.BbsDate
