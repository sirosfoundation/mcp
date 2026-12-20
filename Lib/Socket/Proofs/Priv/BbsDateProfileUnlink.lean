-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.BbsDateProfileRawZK


/-! # Exact raw-profile unlinkability in the socket game -/

open OracleComp OracleSpec ENNReal

namespace Socket.BbsDate.Profile

variable {F G G₂ : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  {u n : ℕ} [DecidableEq G] [SampleableType F] [SampleableType (Nonzero F)]
  [SampleableType G] [SampleableType (Nonzero G)] [DecidableEq (Address F G G₂ u n)]

/-- Both credentials must be valid at the fixed public metadata of the group profile. -/
def admissible (P : Parameters F G G₂ u n) (_ : Unit) (left right : Credential F G u n) : Prop :=
  ValidCredential P left ∧ ValidCredential P right

/-- Both holder presentations yield the same proof and cache distribution from any initial
oracle cache. The BBS retry body performs its original pre-challenge and response checks. -/
theorem presentRaw_private (P : Parameters F G G₂ u n) (req : Unit) (left right : Credential F G u n)
    (h : admissible P req left right) (σ : Cache (Address F G G₂ u n) F) :
    (simulateQ roImpl ((honestRaw P).present req left)).run σ =ᵈ
      (simulateQ roImpl ((honestRaw P).present req right)).run σ := by
  simp only [Honest.present, seqDep, bind_assoc, pure_bind, simulateQ_bind, StateT.run_bind,
    roImpl_liftComp, bind_map_left, simulateQ_pure, StateT.run_pure]
  refine EvalDistEq.bind_right ($ᵗ Nonzero G : ProbComp (Nonzero G)) fun p => ?_
  have hp : p ∈ support ((honest P).sampleOpn left) := by simp [support_uniformSample]
  have hl := honestValid P left h.1 p hp
  have hr := honestValid P right h.2 p hp
  have hb₀ : Related (P.core.withCommitment p) (left.core.withOpening (opening P left p)) :=
    (BbsDate.relatedCheck_iff _ _).mp (hl 0)
  have hb₁ : Related (P.core.withCommitment p) (right.core.withOpening (opening P right p)) :=
    (BbsDate.relatedCheck_iff _ _).mp (hr 0)
  have hr₀ : DateRange.Related (rangeStmt P p) ⟨left.bits, opening P left p⟩ :=
    (DateRange.relatedCheck_iff _ _).mp (hl 1)
  have hr₁ : DateRange.Related (rangeStmt P p) ⟨right.bits, opening P right p⟩ :=
    (DateRange.relatedCheck_iff _ _).mp (hr 1)
  refine EvalDistEq.bind (privPerfect_rawProve (hashIn 0) _ _ _ hb₀ hb₁ σ) fun b => ?_
  exact EvalDistEq.bind (DateRange.privPerfect_entry (hashIn 1) _ _ _ hr₀ hr₁ b.2)
    fun _ => EvalDistEq.rfl

private theorem simulateQ_eq {ι S A : Type} {spec : OracleSpec ι}
    (left right : QueryImpl spec (StateT S ProbComp))
    (h : ∀ t σ, (left t).run σ =ᵈ (right t).run σ) (oa : OracleComp spec A) (σ : S) :
    (simulateQ left oa).run σ =ᵈ (simulateQ right oa).run σ := by
  induction oa using OracleComp.inductionOn generalizing σ with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure]
    exact EvalDistEq.rfl
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    exact EvalDistEq.bind (h t σ) fun z => ih z.1 z.2

/-- **SOCK-3** for the raw typed profile. Every presentation oracle call has the same joint
answer and cache law on either side, so an adaptive adversary has zero advantage. -/
theorem unlinkAdv_raw_eq_zero (P : Parameters F G G₂ u n)
    (A : UnlAdv (Address F G G₂ u n) F Unit (Credential F G u n) (Output F G u n)) :
    unlinkAdv (honestRaw P) (admissible P) A = 0 := by
  classical
  have hExp : unlinkExp (honestRaw P) (admissible P) A false =ᵈ
      unlinkExp (honestRaw P) (admissible P) A true := by
    unfold unlinkExp
    refine EvalDistEq.bind_right _ fun ⟨⟨pairs, st⟩, σ⟩ => ?_
    have h := simulateQ_eq
      (roImplWith (presImpl (honestRaw P) (admissible P) pairs false))
      (roImplWith (presImpl (honestRaw P) (admissible P) pairs true)) (fun t τ => ?_)
      (A.guess st) σ
    · simpa only [map_eq_bind_pure_comp, Function.comp_def] using EvalDistEq.map h Prod.fst
    · rcases t with _ | q
      · exact EvalDistEq.rfl
      · cases hq : pairs[q.2]? with
        | none =>
          simp only [roImplWith, presImpl, hq]
          exact EvalDistEq.rfl
        | some pair =>
          obtain ⟨left, right⟩ := pair
          by_cases ha : admissible P q.1 left right
          · simp only [roImplWith, presImpl, hq, ha, ite_true, Bool.false_eq_true, ite_false]
            exact presentRaw_private P q.1 left right ha τ
          · simp only [roImplWith, presImpl, hq, ha, ite_false]
            exact EvalDistEq.rfl
  unfold unlinkAdv
  rw [hExp.prEvent_eq (· = true), tsub_self, add_zero]

end Socket.BbsDate.Profile
