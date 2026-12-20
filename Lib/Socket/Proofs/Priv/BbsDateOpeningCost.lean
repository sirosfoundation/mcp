-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.BbsDateWordCompleteness

/-! # The single unfiltered commitment opening in the joint simulator comparison -/
open OracleComp OracleSpec ENNReal MeasureTheory
open OracleComp.ProgramLogic.Relational
namespace Socket.BbsDate.Profile

variable {F G G₂ : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  {u n : ℕ} [DecidableEq G] [SampleableType F] [SampleableType (Nonzero F)]
  [SampleableType (Nonzero G)] [DecidableEq (Address F G G₂ u n)]
local notation "H" => Address F G G₂ u n
local notation "Out" => Output F G u n

/-- Replacing the unfiltered uniform opening by a uniform nonidentity commitment
can change the whole proof and final cache only on the unique identity opening. -/
theorem openingRun_conditioned_tv (P : Parameters F G G₂ u n) (cred : Credential F G u n) (σ : Cache H F) :
    letI : MeasurableSpace (Option Out × Cache H F) := ⊤
    measureETVDist (openingRun P cred σ) ((simulateQ roImpl ((honestRaw P).present () cred)).run σ) ≤
      (Nat.card F : ℝ≥0∞)⁻¹ := by
  classical
  let : MeasurableSpace (Option Out × Cache H F) := ⊤
  let : MeasurableSpace F := ⊤
  let C (o : F) := cred.core.msg P.core.index • P.core.Y₀ + o • P.core.Y₁
  let ok (o : F) := C o ≠ 0
  let e : Subtype ok ≃ Nonzero G := commitmentOpeningEquiv _ _ (P.core.cyclic ⟨_,P.Y₁_nonzero⟩) _
  let : SampleableType (Subtype ok) := SampleableType.ofEquiv e.symm
  let run (p : Nonzero G) := (simulateQ roImpl ((honestAt P p).present () cred)).run σ
  let accepted := ($ᵗ Nonzero G) >>= run
  let stop : ProbComp (Option Out × Cache H F) := pure (none, σ)
  have cond : (simulateQ roImpl ((honestRaw P).present () cred)).run σ = accepted := by
    simp only [accepted, run, Honest.present, simulateQ_bind, StateT.run_bind, roImpl_liftComp,
      bind_map_left, map_pure, pure_bind]
  have transported : (($ᵗ Subtype ok) >>= fun a => run (e a)) =ᵈ accepted := by
    simpa only [accepted, bind_map_left] using
      EvalDistEq.bind_left (SampleableType.map_uniformSample_evalDistEq_of_bijective e.bijective) run
  let step (o : F) := if ok o then accepted else stop
  have split : openingRun P cred σ =ᵈ ($ᵗ F) >>= step := by
    refine (uniformFilter_bind ok (fun a => run (e a)) stop).trans ?_
    apply EvalDistEq.bind_right
    intro o
    by_cases h : ok o
    · simpa only [step,h,ite_true] using transported
    · simp [step,h]
  rw [cond, measureETVDist_congr split (EvalDistEq.bind_const ($ᵗ F) accepted).symm]
  let bad : Set F := {o | C o = 0}
  have hi : Function.Injective C := fun a b h =>
    (P.core.cyclic ⟨_, P.Y₁_nonzero⟩).injective (add_left_cancel h)
  have hb : 𝒟[($ᵗ F : ProbComp F)] bad ≤ (Nat.card F : ℝ≥0∞)⁻¹ := by
    rw [← prEvent_eq_evalDist ($ᵗ F) (fun o => C o = 0) Measurable.of_discrete]
    exact SampleableType.prEvent_uniformSample_apply_eq_le hi 0
  refine (measureETVDist_bind_bind_le_of_bad ($ᵗ F) step (fun _ => accepted) Measurable.of_discrete
    Measurable.of_discrete (bad := bad) MeasurableSet.of_discrete 0 (ae_of_all _ fun o ho => ?_)).trans ?_
  · have good : ok o := ho
    simp [step, good, measureETVDist_self]
  · simpa only [zero_mul, add_zero] using hb

set_option exponentiation.threshold 512 in
/-- Both the identity-opening event and the sampler distance are included.
The two proofs use the same signed value and the same commitment. -/
theorem wordHolder_conditioned_tv (P : Parameters F G G₂ u n) (cred : Credential F G u n)
    {r : ℕ} [NeZero r] (hr : r ≤ 2 ^ 256) (codec : Fin r ≃ F) (σ : Cache H F) :
    letI : MeasurableSpace (Option Out × Cache H F) := ⊤
    measureETVDist (holderWordRun P cred codec (wordResidue <$> ($ᵗ Fin (2 ^ 384))) σ)
      ((simulateQ roImpl ((honestRaw P).present () cred)).run σ) ≤
      scalarBudget u n * (2 ^ 128 : ℝ≥0∞)⁻¹ + (Nat.card F : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace (Option Out × Cache H F) := ⊤
  refine (measureETVDist_triangle _ (holderWordRun P cred codec ($ᵗ Fin r) σ) _).trans (add_le_add
    (holder48octets_tv P cred hr codec σ) ?_)
  rw [measureETVDist_congr (holderWordRun_uniform_online_eq P cred codec σ) EvalDistEq.rfl]
  exact openingRun_conditioned_tv P cred σ

end Socket.BbsDate.Profile
