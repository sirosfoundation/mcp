-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryBbsPair
import DeviceBinding.AnonymousReplayPass

/-! A bounded single-coordinate search around one retained original. Earlier
oracle reads can be fixed in a partial table. The scarcity and trial terms
bound misses on unpinned addresses in a fixed private environment. -/

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd
open SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials
set_option maxRecDepth 3500
set_option exponentiation.threshold 1024

variable {K W A V : Type}

def runAt (P : OracleComp (K →ₒ W) A) (words : K → W) : A :=
  simulateQ (r := Id) (fun k => pure (words k)) P

def withPrefix (prior : K → Option W) (P : OracleComp (K →ₒ W) A) : OracleComp (K →ₒ W) A :=
  simulateQ (fun k => match prior k with
    | some w => pure w
    | none => (K →ₒ W).query k) P

theorem withPrefix_run (prior : K → Option W) (P : OracleComp (K →ₒ W) A) (words : K → W) :
    runAt (withPrefix prior P) words = runAt P (fun k => (prior k).getD (words k)) := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind k next ih =>
    cases h : prior k <;> simpa [runAt, withPrefix, simulateQ_bind, simulateQ_spec_query, h] using ih _

theorem withPrefix_budget (prior : K → Option W) (P : OracleComp (K →ₒ W) A) (q : Nat)
    (budget : IsQueryBoundP P (fun _ => True) q) :
    IsQueryBoundP (withPrefix prior P) (fun _ => True) q := by
  apply budget.simulateQ_of_step
  · intro k _
    cases h : prior k with
    | some w => exact isQueryBoundP_pure _ _ _
    | none => exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
  · intro k h
    exact (h trivial).elim

variable [DecidableEq K]

private theorem score_read (P : OracleComp (K →ₒ W) A) (pick : A → K) (words : K → W) :
    pick (runAt P words) ∈ visitSet (P >>= fun a => (K →ₒ W).query (pick a)) words := by
  induction P using OracleComp.inductionOn with
  | pure _ => exact Finset.mem_insert_self ..
  | query_bind k next ih =>
    rw [bind_assoc]
    exact Finset.mem_insert_of_mem (ih (words k))

private theorem scale {M N a b : Nat} (hm : 0 < M) (hn : 0 < N) (count : N*a ≤ M*b) :
    (a : ENNReal) / M ≤ (b : ENNReal) / N := by
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast]
  apply (div_le_div_iff₀ (by exact_mod_cast hm) (by exact_mod_cast hn)).mpr
  exact_mod_cast (show a*N ≤ b*M by simpa only [Nat.mul_comm] using count)

variable [DecidableEq W] [DecidableEq V] [Fintype K] [Fintype W] [SampleableType W] [Nonempty W]

/-- Search samples independent replacement words and returns the first successful
word along with the original table. The original, wallet and verifier form one
conditional program and all trials reuse its environment. -/
noncomputable def attempt (P : OracleComp (K →ₒ W) A) (score : A → Bool) (root : A → K)
    (project : K → W → V) (T : Nat) : ProbComp ((K → W) × Option W) := do
  let c ← $ᵗ (K → W)
  (fun xs => (c, firstPassing (partnerTest (runAt P) score root project c) xs)) <$> ($ᵗ (Fin T → W) : ProbComp _)

/-- For q oracle queries plus one selected-address observation, bound misses
on retained accepting originals. The fiber bound controls projected challenges.
The right side depends only on the alphabet, budget and search parameters. -/
theorem attempt_miss (P : OracleComp (K →ₒ W) A) (score : A → Bool) (root : A → K)
    (project : K → W → V) (zero : W) (q ell h T : Nat)
    (budget : IsQueryBoundP P (fun _ => True) q)
    (fiber : ∀ k v, (Finset.univ.filter fun w => project k w = project k v).card ≤ ell) :
    Pr{let z ← attempt P score root project T}[score (runAt P z.1) = true ∧ z.2 = none] ≤
      (((q+1) * (ell+h) : Nat) : ENNReal) / (Fintype.card W : Nat) + searchTail (Fintype.card W) h T := by
  classical
  let acc := Finset.univ.filter fun c => score (runAt P c) = true
  let pick := root ∘ runAt P
  let good := fun c w => project (pick c) w ≠ project (pick c) (c (pick c))
  let rare := acc.filter fun c => (usable acc pick good c).card ≤ h
  let witness := P >>= fun a => (K →ₒ W).query (root a)
  have spent : IsQueryBoundP witness (fun _ => True) (q+1) :=
    isQueryBoundP_bind budget fun _ _ => (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
  have count := projected_auxiliary_centers witness (q+1) spent zero acc pick
    (fun c _ => score_read P root c) (fun c => project (pick c)) ell h (fun c _ => fiber _ _)
  have scarce : Pr{let c ← $ᵗ (K → W)}[c ∈ rare] ≤
      (((q+1) * (ell+h) : Nat) : ENNReal) / (Fintype.card W : Nat) := by
    rw [SampleableType.prEvent_uniformSample]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact scale Fintype.card_pos Fintype.card_pos (count.trans_eq (Nat.mul_assoc ..))
  unfold attempt
  refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun c => c ∈ rare) _ ?_).trans
    (add_le_add scarce le_rfl)
  intro c _ regular
  rw [prEvent_map]
  by_cases ha : score (runAt P c) = true
  · simp only [ha, true_and]
    let test := partnerTest (runAt P) score root project c
    have same : (Finset.univ.filter fun w => test w = true) = usable acc pick good c := by
      ext w
      simp [test, partnerTest, acc, pick, good, mem_usable, alternatives, and_assoc]
    have many : h < (Finset.univ.filter fun w => test w = true).card := by
      rw [same]
      apply Nat.lt_of_not_ge
      exact fun small => regular (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩,small⟩)
    rw [SampleableType.prEvent_uniformSample, count_misses, Fintype.card_fun, Fintype.card_fin]
    unfold searchTail
    push_cast
    apply ENNReal.div_le_div_right
    exact_mod_cast Nat.pow_le_pow_left (Nat.sub_le_sub_left many _) T
  · simp [ha]

omit [DecidableEq W] [Fintype K] [Fintype W] [SampleableType W] [Nonempty W] in
/-- The selected word from a successful trial preserves every previously read
cell and replaces only the selected free coordinate in the effective table. -/
theorem prefix_update (prior : K → Option W) (c : K → W) (k : K) (w : W)
    (fresh : prior k = none) :
    (fun j => (prior j).getD (Function.update c k w j)) =
      Function.update (fun j => (prior j).getD (c j)) k w := by
  funext j
  by_cases eq : j = k
  · simp [eq, fresh]
  · simp [Function.update_of_ne eq]

/-- Search around a SHAKE root whose reply was not fixed by registration
or issuance. A pinned root is excluded from scoring and must be charged
separately by any theorem about all accepted originals. -/
theorem shake_miss (prior : BindingDigest → Option Prefix128)
    (P : OracleComp DigestShake A) (accepted : A → Bool) (root : A → BindingDigest)
    (q h T : Nat) (budget : IsQueryBoundP P (fun _ => True) q) :
    let eligible := fun a => accepted a && (prior (root a)).isNone
    let prog := withPrefix prior P
    Pr{let z ← attempt prog eligible root (fun _ w => w) T}[
      eligible (runAt prog z.1) = true ∧ z.2 = none] ≤
      (((q+1) * (1+h) : Nat) : ENNReal) / (Fintype.card Prefix128 : Nat) +
        searchTail (Fintype.card Prefix128) h T := by
  intro eligible prog
  exact attempt_miss prog eligible root (fun _ w => w) 0 q 1 h T
    (withPrefix_budget prior P q budget) (fun _ v => by
      rw [show (Finset.univ.filter fun w : Prefix128 => w = v) = {v} by ext w; simp]
      exact le_of_eq (Finset.card_singleton v))

/-- BBS uses the scalar actually derived from the replaced first block and
the fixed exterior SHA function. The fiber term is the BBS scalar fiber,
and the trials test the scalar change on the original seed. -/
theorem bbs_miss (prior : BindingDigest → Option BindingDigest)
    (outside : ByteArray → BindingDigest) (P : OracleComp (BindingDigest →ₒ BindingDigest) A)
    (accepted : A → Bool) (payload : A → ByteArray) (q h V' : Nat)
    (budget : IsQueryBoundP P (fun _ => True) q) :
    let seed := fun a => outside (b0Key (payload a) bbsTag)
    let eligible := fun a => accepted a && (prior (seed a)).isNone
    let prog := withPrefix prior P
    Pr{let z ← attempt prog eligible seed (bbsProject outside) V'}[
      eligible (runAt prog z.1) = true ∧ z.2 = none] ≤ bbsAllowance q h V' := by
  intro seed eligible prog
  exact attempt_miss prog eligible seed (bbsProject outside) 0 q bbsFiberBound h V'
    (withPrefix_budget prior P q budget) (fun k v => first_bbs_fiber _ _)

end DeviceBinding.AnonymousEnrollment.Search
