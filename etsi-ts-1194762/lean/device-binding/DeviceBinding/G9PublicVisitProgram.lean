-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9PublicVisitRounds
import DeviceBinding.AuxiliaryTransferRaw

/-! A physical query budget for the first-accepting algorithm.
A selected but unread cell is one extra possible address per role.
Changing it cannot change the run or the selected address. -/
open OracleComp OracleSpec ENNReal Rewinding Star Socket.FirstAccepting
open scoped Classical

namespace DeviceBinding.PublicRounds
open SharedShaReplay.AuxiliaryTransfer SharedShaReplay.ShakeFork.Counting
set_option maxHeartbeats 1500000

variable {W A : Type} {n m : ℕ}

theorem run_unread (P : OracleComp (Fin n →ₒ W) A) (c : Fin n → W) (j : Fin n) (w : W)
    (miss : j ∉ visitSet P c) :
    run P (Function.update c j w) = run P c := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind k next ih =>
    change j ∉ insert k (visitSet (next (c k)) c) at miss
    rw [Finset.mem_insert, not_or] at miss
    change run (next ((Function.update c j w) k)) (Function.update c j w) = run (next (c k)) c
    rw [Function.update_of_ne (Ne.symm miss.1)]
    exact ih _ miss.2

variable [Fintype W] [DecidableEq W]
variable (P : OracleComp (Fin n →ₒ W) A) (score : A → Bool)
    (pick : A → Fin m → Fin n)

def atIndex (i : Fin m) (a : A) := some (pick a i)

omit [Fintype W] [DecidableEq W] in
theorem chargeBound_of_reads (owner : Fin n → Fin m) (assigned : ∀ a i, owner (pick a i) = i)
    {q : ℕ} (budget : IsQueryBoundP P (fun _ => True) q) :
    ChargeBound (run P) (fun _ => score) (atIndex pick) (q + m) := by
  classical
  intro c
  let cells := visitSet P c ∪ Finset.univ.image (pick (run P c))
  let slots := fun j => {i : Fin m | ∃ w, chosen (run P) (fun _ => score) (atIndex pick)
    (Function.update c j w) j i}
  have locate (j : Fin n) (i : Fin m) (hit : i ∈ slots j) : j ∈ cells ∧ i = owner j := by
    obtain ⟨w,_,someEq⟩ := hit
    have eq := Option.some.inj someEq
    change pick (run P (Function.update c j w)) i = j at eq
    refine ⟨?_,(assigned _ _).symm.trans (congrArg owner eq)⟩
    by_cases h : j ∈ visitSet P c
    · exact Finset.mem_union.mpr (.inl h)
    rw [run_unread P c j w h] at eq
    exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩))
  have one (j : Fin n) : (slots j).ncard ≤ if j ∈ cells then 1 else 0 := by
    by_cases h : j ∈ cells
    · rw [ite_eq_left h]
      have sub : slots j ⊆ {owner j} := fun i hi => (locate j i hi).2
      simpa using Set.ncard_le_ncard sub
    · rw [ite_eq_right h]
      have empty : slots j = ∅ := Set.eq_empty_of_forall_notMem fun i hi => h (locate j i hi).1
      simp [empty]
  apply (Finset.sum_le_sum fun j _ => one j).trans
  have b : cells.card ≤ q + m := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add (visitSet_budget P c q budget) ?_)
    exact Finset.card_image_le.trans (by simp)
  simpa only [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,Nat.cast_id] using b

variable [SampleableType W]

noncomputable def search : ProbComp (Result m n W A) :=
  attempt (run P) (fun _ => score) (atIndex pick) (fun _ a _ => score a)

variable (owner : Fin n → Fin m) (assigned : ∀ a i, owner (pick a i) = i)
    {q : ℕ} (budget : IsQueryBoundP P (fun _ => True) q)
    (compatible : (Fin n → W) → Fin m → W → W → Bool)

include assigned budget in
theorem search_cost : expRuns (search P score pick) ≤ 1 + ((q+m : ℕ) : ℝ≥0∞) := by
  exact cost _ _ _ _ (fun c ha i => ⟨pick (run P c) i,rfl,ha⟩)
    (chargeBound_of_reads P score pick owner assigned budget)

include assigned budget in
theorem search_failure {ℓ : ℕ}
    (fiber : ∀ c, score (run P c) = true → ∀ i,
      let old := c (pick (run P c) i)
      compatible c i old old = false ∧
        (Finset.univ.filter fun w => compatible c i old w = false).card ≤ ℓ) :
    Pr{let z ← search P score pick}[score z.1.2.1 = true ∧ ¬ Matched (atIndex pick) compatible z] ≤
      (((q+m : ℕ) : ℝ≥0∞) * ℓ) / Fintype.card W := by
  apply failure (run P) (fun _ => score) (atIndex pick) (fun _ a _ => score a)
    compatible (fun c ha i => ⟨pick (run P c) i,rfl,ha⟩)
    (chargeBound_of_reads P score pick owner assigned budget)
  intro c hc i j hj
  cases Option.some.inj hj
  exact fiber c hc i

theorem search_marginal : (fun r => (r.1.1,r.1.2.1)) <$> search P score pick =ᵈ
    (fun c => (c,run P c)) <$> ($ᵗ (Fin n → W) : ProbComp _) :=
  marginal (run P) (fun _ => score) (atIndex pick) (fun _ a _ => score a)

theorem search_sound {z : Result m n W A}
    (seen : z ∈ support (search P score pick))
    (ok : Matched (atIndex pick) compatible z) :
    z.1.2.1 = run P z.1.1 ∧ score z.1.2.1 = true ∧ ∃ rs, z.1.2.2 = some rs ∧ ∀ i,
      let j := pick z.1.2.1 i
      (rs i).1 ≠ z.1.1 j ∧ compatible z.1.1 i (z.1.1 j) (rs i).1 = true ∧
      (rs i).2 = run P (Function.update z.1.1 j (rs i).1) ∧
      pick (rs i).2 i = j ∧ score (rs i).2 = true := by
  obtain ⟨eq,h,rs,hr,all⟩ := attempt_sound (run P) (fun _ => score) (atIndex pick)
    (fun _ a _ => score a) compatible seen ok
  refine ⟨eq,h,rs,hr,fun i => ?_⟩
  obtain ⟨j,hj,hx,hc,he,ha,hv⟩ := all i
  cases Option.some.inj hj
  exact ⟨hx,hc,he,Option.some.inj ha,hv⟩

end DeviceBinding.PublicRounds
