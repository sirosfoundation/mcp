-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9DeviceAlias

/-! # Charging device aliases on actual first-accepting siblings

At centres with few colliding replacement words, use the existing
first-accepting bound with an auxiliary comparison. Charge the other
centres on the original marginal. Neither the search nor its stopping rule
depends on this comparison or on the counting threshold. -/

namespace DeviceBinding.SharedShaReplay.FourEntry.PublicFour
open OracleComp OracleSpec SharedShaXmd AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open DeviceBinding.PublicRounds ENNReal Star
open scoped Classical
noncomputable section
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2300000
set_option maxRecDepth 8000

variable {A : Type} (dev : A → DeviceFrame) (P : OracleComp RawSHA A)

/-- Use the pivot of the original unsigned device frame and compare
both inner digest addresses on the same initial physical table. -/
def aliasTrial (H : PublicSHA) (w : BindingDigest) : Prop :=
  let x := dev (run P H)
  let y := dev (run P (substitute H x.key w))
  x.key.1 ≠ y.key.1 ∧ H x.key.1 = H y.key.1

def manyAliasTrials (H : PublicSHA) (cut : ℕ) : Prop :=
  cut < (Finset.univ.filter (aliasTrial dev P H)).card

private def acceptsAliasWord (H : PublicSHA) (cut : ℕ) :
    Fin 4 → BindingDigest → BindingDigest → Bool :=
  Fin.snoc (fun _ old w => decide (w ≠ old))
    (fun old w => decide (w ≠ old ∧ (manyAliasTrials dev P H cut ∨ ¬ aliasTrial dev P H w)))

private theorem fewAlias (H : PublicSHA) (cut : ℕ) (i : Fin 4) (old : BindingDigest) :
    acceptsAliasWord dev P H cut i old old = false ∧
    (Finset.univ.filter fun w => acceptsAliasWord dev P H cut i old w = false).card ≤ cut + 1 := by
  cases i using Fin.lastCases with
  | cast j =>
    simp only [acceptsAliasWord, Fin.snoc_castSucc]
    refine ⟨by simp, le_trans ?_ (Nat.le_add_left 1 cut)⟩
    exact Finset.card_le_one.mpr (by
      intro x hx y hy
      simp at hx hy
      exact hx.trans hy.symm)
  | last =>
    simp only [acceptsAliasWord, Fin.snoc_last]
    refine ⟨by simp, ?_⟩
    by_cases many : manyAliasTrials dev P H cut
    · apply le_trans _ (Nat.le_add_left 1 cut)
      exact Finset.card_le_one.mpr (by
        intro x hx y hy
        simp [many] at hx hy
        exact hx.trans hy.symm)
    have bound := Nat.le_of_not_gt many
    refine le_trans (Finset.card_le_card ?_) ((Finset.card_insert_le old _).trans
      (Nat.add_le_add_right bound 1))
    intro w hit
    by_cases h : w = old
    · exact Finset.mem_insert.mpr (.inl h)
    simp [many,h] at hit
    exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩))

variable {b n : ℕ} (C : Cover b) (number : Coordinate b ≃ Fin n)
  (outside : PublicSHA) (msg : A → Fin 3 → ByteArray) (s : Selection C outside dev) (score : A → Bool)

/-- Pointwise in the outside table. At most cut colliding replacements
and the unchanged word are charged to first acceptance. The residual
event depends on the uniform original words alone. -/
theorem deviceAlias_cut (registered : ∀ a, Alias.Registered (dev a).tail)
    {q : ℕ} (costP : IsQueryBoundP P (fun _ => True) q) (cut : ℕ) :
    Pr{let z ← joint C number outside msg dev s P score}[DeviceAlias C number outside dev z] ≤
      (((q+4 : ℕ) : ℝ≥0∞) * (cut + 1 : ℕ)) / Fintype.card BindingDigest +
      Pr{let c ← $ᵗ (Words n)}[manyAliasTrials dev P (sha C number outside c) cut] := by
  let client := simulateQ (route C number outside) P
  let keys := pick C number outside msg dev s
  let check := fun c => acceptsAliasWord dev P (sha C number outside c) cut
  let E := joint C number outside msg dev s P score
  let missed := fun z : Response n A => score z.1.2.1 = true ∧ ¬ Matched (atIndex keys) check z
  let heavy := fun z : Response n A => manyAliasTrials dev P (sha C number outside z.1.1) cut
  have loss := search_failure client score keys (owner number) (role C number outside msg dev s)
    (budget C number P outside costP) check (fun c _ i => fewAlias dev P _ cut i _)
  have marginal := (search_marginal client score keys).prEvent_eq
    (fun z => manyAliasTrials dev P (sha C number outside z.1) cut)
  simp only [prEvent_map] at marginal
  refine (prEvent_mono_of_support E _ (fun z => missed z ∨ heavy z) ?_).trans
    ((prEvent_or_le E missed heavy).trans (add_le_add loss marginal.le))
  intro z hz collision
  obtain ⟨rs,retained,diff,samePreimage⟩ := collision
  have bad := Alias.preimage_eq (registered z.1.2.1) (registered (rs (Fin.last 3)).2) diff samePreimage
  by_cases many : heavy z
  · exact .inr many
  left
  have any : Matched (atIndex keys) (fun _ _ _ _ => true) z := by
    refine ⟨rs,retained,?_⟩
    simp [Socket.FirstAccepting.keep, atIndex]
  refine ⟨(search_sound client score keys _ hz any).2.1, ?_⟩
  intro ok
  obtain ⟨eq,_,rs',returned,all⟩ := search_sound client score keys check hz ok
  have same := Option.some.inj (returned.symm.trans retained)
  subst rs'
  obtain ⟨_,passed,child,_,_⟩ := all (Fin.last 3)
  simp only [check, acceptsAliasWord, Fin.snoc_last, decide_eq_true_eq] at passed
  apply passed.2.resolve_left many
  unfold client at eq child
  unfold keys at child
  rw [exactRun] at eq
  rw [exactRun,update,device_address C number outside msg dev s _ z.1.1] at child
  rw [child,eq] at bad
  exact ⟨bad.1,bad.2.1⟩

end
end DeviceBinding.SharedShaReplay.FourEntry.PublicFour
