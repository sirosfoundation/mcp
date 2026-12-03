-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.BbsDateWordUnlink

/-! # Exact unlinkability for the unfiltered uniform BBS/date opening -/

open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational

namespace Socket.BbsDate.Profile

variable {F G G₂ : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  {u n : ℕ} [DecidableEq G] [SampleableType F] [SampleableType (Nonzero F)]
  [SampleableType (Nonzero G)] [DecidableEq (Address F G G₂ u n)]
local notation "H" => Address F G G₂ u n
local notation "Out" => Output F G u n
local notation "Cred" => Credential F G u n

private noncomputable def fullOpening (P : Parameters F G G₂ u n) (cred : Cred) : F ≃ G :=
  (Equiv.ofBijective (fun o : F => o • P.core.Y₁) (P.core.cyclic ⟨_, P.Y₁_nonzero⟩)).trans
    (Equiv.addLeft (cred.core.msg P.core.index • P.core.Y₀))

omit [DecidableEq G] [SampleableType F] [SampleableType (Nonzero F)] [SampleableType (Nonzero G)]
  [DecidableEq H] in
private theorem fullOpening_apply (P : Parameters F G G₂ u n) (cred : Cred) (o : F) :
    fullOpening P cred o = cred.core.msg P.core.index • P.core.Y₀ + o • P.core.Y₁ := rfl

variable [SampleableType G]

/-- At each accepted public commitment, both valid credentials have the same
joint BBS/date response and ROM-cache law. -/
theorem presentAt_private (P : Parameters F G G₂ u n) (p : Nonzero G) (left right : Cred)
    (h : admissible P () left right) (σ : Cache H F) :
    (simulateQ roImpl ((honestAt P p).present () left)).run σ =ᵈ
      (simulateQ roImpl ((honestAt P p).present () right)).run σ := by
  simp only [Honest.present, honestAt, seqDep, bind_assoc, pure_bind, simulateQ_bind, StateT.run_bind,
    simulateQ_pure, StateT.run_pure, liftComp_pure]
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

/-- Uniform opening scalars map bijectively to the full group. Both credentials
return a refusal with the original cache at the unique identity point. -/
theorem openingRun_private (P : Parameters F G G₂ u n) (left right : Cred)
    (h : admissible P () left right) (σ : Cache H F) :
    openingRun P left σ =ᵈ openingRun P right σ := by
  classical
  let atPoint (cred : Cred) (p : G) : ProbComp (Option Out × Cache H F) :=
    if hp : p ≠ 0 then (simulateQ roImpl ((honestAt P ⟨p, hp⟩).present () cred)).run σ
    else pure (none, σ)
  have law (cred : Cred) : openingRun P cred σ =ᵈ ($ᵗ G >>= atPoint cred) := by
    have hu := SampleableType.map_uniformSample_evalDistEq_of_bijective (fullOpening P cred).bijective
    have he := EvalDistEq.bind_left hu (atPoint cred)
    refine EvalDistEq.trans ?_ he
    simp only [openingRun, bind_map_left]
    refine EvalDistEq.bind_right ($ᵗ F) fun o => ?_
    rw [fullOpening_apply]
  refine (law left).trans ((EvalDistEq.bind_right ($ᵗ G) fun p => ?_).trans (law right).symm)
  by_cases hp : p ≠ 0
  · simpa only [atPoint, dite_eq_left hp] using presentAt_private P ⟨p, hp⟩ left right h σ
  · simp only [atPoint, dite_eq_right hp]
    exact EvalDistEq.rfl

private noncomputable def unfilteredImpl (P : Parameters F G G₂ u n) (pairs : List (Cred × Cred))
    (side : Bool) : QueryImpl ((Unit × ℕ) →ₒ Option Out) (StateT (Cache H F) ProbComp) :=
  fun q σ => do
    let choice ← selectedOffer P pairs side q
    match choice with
    | none => pure (none, σ)
    | some cred => openingRun P cred σ

/-- The uniform-scalar reference game preserves the identity refusal, the
real retry logic, and the same adaptive public random oracle. -/
noncomputable def uniformOpeningUnlinkWorld (P : Parameters F G G₂ u n)
    (A : UnlAdv H F Unit Cred Out) (side : Bool) : ProbComp Bool := do
  let ((pairs,s), σ) ← (simulateQ roImpl A.choose).run (fun _ => none)
  Prod.fst <$> (simulateQ (roImplWith (unfilteredImpl P pairs side)) (A.guess s)).run σ

private theorem run_eq_of_step {ι S A : Type} {spec : OracleSpec ι}
    (a b : QueryImpl spec (StateT S ProbComp))
    (h : ∀ t σ, (a t).run σ =ᵈ (b t).run σ) (p : OracleComp spec A) (σ : S) :
    (simulateQ a p).run σ =ᵈ (simulateQ b p).run σ := by
  induction p using OracleComp.inductionOn generalizing σ with
  | pure _ => exact EvalDistEq.rfl
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    exact EvalDistEq.bind (h t σ) fun z => ih z.1 z.2

/-- Even an observer interleaving arbitrary proof and oracle queries sees the
same exact distribution from the two admissible credential lists. -/
theorem uniformOpeningUnlinkWorld_private (P : Parameters F G G₂ u n)
    (A : UnlAdv H F Unit Cred Out) :
    uniformOpeningUnlinkWorld P A false =ᵈ uniformOpeningUnlinkWorld P A true := by
  classical
  unfold uniformOpeningUnlinkWorld
  refine EvalDistEq.bind_right _ fun ⟨⟨pairs,s⟩,σ⟩ => ?_
  refine EvalDistEq.map (run_eq_of_step _ _ (fun t τ => ?_) (A.guess s) σ) Prod.fst
  rcases t with _ | q
  · exact EvalDistEq.rfl
  · cases hq : pairs[q.2]? with
    | none =>
      simp [roImplWith, unfilteredImpl, StateT.run, selectedOffer, hq]
    | some pair =>
      obtain ⟨l,r⟩ := pair
      by_cases ha : admissible P q.1 l r
      · simpa [roImplWith, unfilteredImpl, StateT.run, selectedOffer, hq, Option.bind, ha] using
          openingRun_private P l r ha τ
      · simp [roImplWith, unfilteredImpl, StateT.run, selectedOffer, hq, Option.bind, ha]

omit [SampleableType (Nonzero F)] [SampleableType (Nonzero G)] [SampleableType G] in
private theorem observe_early_eager (P : Parameters F G G₂ u n)
    {r : ℕ} [NeZero r] (codec : Fin r ≃ F) (draw : ProbComp (Fin r))
    (offer : (Unit × ℕ) → ProbComp (Option Cred))
    (p : OracleComp ((unifSpec + (H →ₒ F)) + ((Unit × ℕ) →ₒ Option Out)) Bool) (σ : Cache H F) :
    observeHolder offer (fun c => wordHolder true P c codec draw) p σ =ᵈ
      observeHolder offer (fun c => wordHolder false P c codec draw) p σ := by
  have e := OracleObservation.simulate (withHolder (provided offer (fun c => wordHolder true P c codec draw)))
    (withHolder (provided offer (fun c => wordHolder false P c codec draw))) (fun t => ?_) p
  · simpa only [bind_pure, observeHolder] using e pure σ
  · rcases t with _ | q
    · exact fun _ _ => EvalDistEq.rfl
    · unfold withHolder provided
      refine OracleObservation.bind (fun _ _ => EvalDistEq.rfl) fun oc => ?_
      cases oc with
      | none => exact fun _ _ => EvalDistEq.rfl
      | some c => exact wordHolder_early_equiv P c codec draw

set_option exponentiation.threshold 512 in
set_option maxHeartbeats 1500000 in
omit [SampleableType G] in
private theorem wordUnlinkWorld_uniform_tv (P : Parameters F G G₂ u n) {r : ℕ} [NeZero r]
    (hr : r ≤ 2 ^ 256) (codec : Fin r ≃ F) (A : UnlAdv H F Unit Cred Out)
    (qp : ℕ) (hq : ∀ s, IsQueryBoundP (A.guess s) (· matches .inr _) qp) (side : Bool) :
    letI : MeasurableSpace Bool := ⊤
    measureETVDist (wordUnlinkWorld P codec A side) (uniformOpeningUnlinkWorld P A side) ≤
      qp * (scalarBudget u n * (2 ^ 128 : ℝ≥0∞)⁻¹) := by
  let : MeasurableSpace Bool := ⊤
  let : MeasurableSpace (Bool × Cache H F) := ⊤
  let draw : ProbComp (Fin r) := wordResidue <$> ($ᵗ Fin (2 ^ 384))
  let eager := fun c => wordHolder false P c codec draw
  unfold wordUnlinkWorld uniformOpeningUnlinkWorld
  refine tv_bind_discrete_le _ _ _ _ fun ⟨⟨pairs,s⟩,σ⟩ => ?_
  rw [measureETVDist_congr (observe_early_eager P codec draw (selectedOffer P pairs side) (A.guess s) σ)
    EvalDistEq.rfl]
  simp only [observeHolder, OracleObservation.output, withHolder_run]
  refine (measureETVDist_map_le _ _ Prod.fst Measurable.of_discrete).trans ?_
  have hcount : IsQueryBoundP (A.guess s)
      (fun t : ((unifSpec + (H →ₒ F)) + ((Unit × ℕ) →ₒ Option Out)).Domain => t matches .inr _) qp := hq s
  refine measureETVDist_simulateQ_run_le_queryBoundP_mul _ _ (· matches .inr _)
    (fun t ht τ => ?_) (fun t ht τ => ?_) (A.guess s) (by
      convert hcount using 1
      funext t
      cases t <;> rfl) σ
  · rcases t with _ | q
    · contradiction
    · let : MeasurableSpace (Option Out × Cache H F) := ⊤
      simp only [roImplWith, provided, simulateQ_bind, StateT.run_bind, roImpl_liftComp, bind_map_left]
      change measureETVDist
        ((selectedOffer P pairs side q) >>= fun oc => (simulateQ roImpl (match oc with
          | none => pure none
          | some c => eager c)).run τ)
        ((selectedOffer P pairs side q) >>= fun oc => match oc with
          | none => pure (none, τ)
          | some c => openingRun P c τ) ≤ _
      refine tv_bind_discrete_le _ _ _ _ fun oc => ?_
      cases oc with
      | none => simp [measureETVDist_self]
      | some c =>
        rw [wordHolder_eager_run]
        exact (measureETVDist_congr EvalDistEq.rfl (holderWordRun_uniform_online_eq P c codec τ)).ge.trans
          (holder48octets_tv P c hr codec τ)
  · rcases t with _ | _
    · rfl
    · exact (ht rfl).elim

set_option exponentiation.threshold 512 in
/-- The two original word-sampled games differ by at most their two sampler
errors. Identity refusal is retained exactly in the common reference law. -/
theorem wordHolder_unlinkability_uniformOpening (P : Parameters F G G₂ u n)
    {r : ℕ} [NeZero r] (hr : r ≤ 2 ^ 256) (codec : Fin r ≃ F) (A : UnlAdv H F Unit Cred Out)
    (qp : ℕ) (hq : ∀ s, IsQueryBoundP (A.guess s) (· matches .inr _) qp) :
    ENNReal.absDiff (Pr{let b ← wordUnlinkWorld P codec A false}[b = true])
      (Pr{let b ← wordUnlinkWorld P codec A true}[b = true]) ≤
      2 * (qp * (scalarBudget u n * (2 ^ 128 : ℝ≥0∞)⁻¹)) := by
  let : MeasurableSpace Bool := ⊤
  let prob (p : ProbComp Bool) := Pr{let b ← p}[b = true]
  have h := (uniformOpeningUnlinkWorld_private P A).prEvent_eq (· = true)
  rw [two_mul]
  refine (ENNReal.absDiff_triangle _ (prob (uniformOpeningUnlinkWorld P A false)) _).trans (add_le_add
    ((absDiff_le_tv _ _).trans (wordUnlinkWorld_uniform_tv P hr codec A qp hq false)) ?_)
  rw [show prob (uniformOpeningUnlinkWorld P A false) = prob (uniformOpeningUnlinkWorld P A true) from h]
  rw [show ENNReal.absDiff (prob (uniformOpeningUnlinkWorld P A true)) (prob (wordUnlinkWorld P codec A true)) =
      ENNReal.absDiff (prob (wordUnlinkWorld P codec A true)) (prob (uniformOpeningUnlinkWorld P A true)) from add_comm _ _]
  exact (absDiff_le_tv _ _).trans (wordUnlinkWorld_uniform_tv P hr codec A qp hq true)

end Socket.BbsDate.Profile
