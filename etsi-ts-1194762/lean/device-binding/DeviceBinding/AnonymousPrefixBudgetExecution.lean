-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPrefixBudgetDigest

/-! # The lazy SHA state at the pre-nonce cut -/

namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec ENNReal SharedShaReplay SharedShaXmd
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.ShakeFork

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem rawRun_bindFixed {A B : Type} (shake : ByteArray → Prefix128)
    (P : OracleComp MixedPublicReads A) (next : A → OracleComp MixedPublicReads B) (table : Cache) :
    runPublic (fixedMixedShake shake (P >>= next)) table =
      (runPublic (fixedMixedShake shake P) table >>= fun out =>
        runPublic (fixedMixedShake shake (next out.1)) out.2) := by
  simp only [fixedMixedShake, simulateQ_bind, runPublic, StateT.run_bind]

private theorem shaCons_eq_update (log : List PrefixHashRead) (table : SharedShaXmd.Cache)
    (agrees : ∀ k, PrefixHashRead.shaAt k log = table k) (addr : ByteArray) (value : BindingDigest) :
    ∀ k, PrefixHashRead.shaAt k (.sha addr value :: log) = Function.update table addr (some value) k := by
  intro k
  by_cases eq : k = addr
  · subst k
    simp [PrefixHashRead.shaAt]
  · simp [PrefixHashRead.shaAt, eq, agrees]

/-- Every fixed-SHAKE execution retains the exact lazily assigned SHA cells
in the log, and its output is reachable in the open mixed program. -/
theorem recordPrefixFrom_sha_sound {A : Type} (P : OracleComp MixedPublicReads A)
    (shake : ByteArray → Prefix128) (log : List PrefixHashRead) (table : SharedShaXmd.Cache)
    (agrees : ∀ k, PrefixHashRead.shaAt k log = table k)
    {out : (A × List PrefixHashRead) × SharedShaXmd.Cache}
    (seen : out ∈ support (runPublic (fixedMixedShake shake (recordPrefixFrom P log)) table)) :
    out.1 ∈ support (recordPrefixFrom P log) ∧ ∀ k, PrefixHashRead.shaAt k out.1.2 = out.2 k := by
  induction P using OracleComp.inductionOn generalizing log table with
  | pure a =>
    change out ∈ support (pure ((a, log), table) : ProbComp _) at seen
    rw [support_pure, Set.mem_singleton_iff] at seen
    subst out
    exact ⟨by simp [recordPrefixFrom], agrees⟩
  | query_bind q cont ih =>
    rw [recordPrefixFrom_query, mem_support_bind_iff]
    rw [recordPrefixFrom_query, rawRun_bindFixed] at seen
    have take (r : MixedPublicReads.Range q) (nextTable : SharedShaXmd.Cache)
        (matched : ∀ k, PrefixHashRead.shaAt k (recordPrefixRead q r log) = nextTable k)
        (continued : out ∈ support (runPublic
          (fixedMixedShake shake (recordPrefixFrom (cont r) (recordPrefixRead q r log))) nextTable)) :
        (∃ r, r ∈ support (MixedPublicReads.query q :
          OracleComp MixedPublicReads (MixedPublicReads.Range q)) ∧
          out.1 ∈ support (recordPrefixFrom (cont r) (recordPrefixRead q r log))) ∧
          ∀ k, PrefixHashRead.shaAt k out.1.2 = out.2 k := by
      obtain ⟨openReach, same⟩ := ih r (recordPrefixRead q r log) nextTable matched continued
      exact ⟨⟨r, by simp, openReach⟩, same⟩
    rcases q with (n | addr) | addr
    · change out ∈ support (((fun r => (r, table)) <$> (unifSpec.query n : ProbComp (Fin (n + 1)))) >>= _)
        at seen
      rw [mem_support_bind_iff] at seen
      obtain ⟨answer, answered, next⟩ := seen
      rw [support_map] at answered
      obtain ⟨r, _, rfl⟩ := answered
      exact take r table agrees next
    · cases h : table addr with
      | some value =>
        have kept (k : ByteArray) : PrefixHashRead.shaAt k (.sha addr value :: log) = table k := by
          by_cases eq : k = addr
          · subst k
            simp [PrefixHashRead.shaAt, h]
          · simp [PrefixHashRead.shaAt, eq, agrees]
        have hold : runPublic (fixedMixedShake shake
            (MixedPublicReads.query (.inl (.inr addr)) : OracleComp MixedPublicReads BindingDigest)) table =
            pure (value, table) := by
          simp [fixedMixedShake, Signing.ReplayAuxiliary.resolve, runPublic, Signing.Table.impl, StateT.run, h]
        rw [hold, pure_bind] at seen
        exact take value table kept seen
      | none =>
        have added : runPublic (fixedMixedShake shake
            (MixedPublicReads.query (.inl (.inr addr)) : OracleComp MixedPublicReads BindingDigest)) table =
            (fun v => (v, Function.update table addr (some v))) <$> ($ᵗ BindingDigest) := by
          simp only [fixedMixedShake, simulateQ_spec_query, Signing.ReplayAuxiliary.resolve,
            runPublic, Signing.Table.impl, StateT.run, h]
          rfl
        rw [added, bind_map_left, mem_support_bind_iff] at seen
        obtain ⟨value, _, next⟩ := seen
        exact take value _ (shaCons_eq_update log table agrees addr value) next
    · have settled : runPublic (fixedMixedShake shake
          (MixedPublicReads.query (.inr addr) : OracleComp MixedPublicReads Prefix128)) table =
          pure (shake addr, table) := by
        simp [fixedMixedShake, Signing.ReplayAuxiliary.resolve, runPublic]
      rw [settled, pure_bind] at seen
      exact take (shake addr) table agrees seen

/-- In a fixed SHAKE world, recording the mixed run preserves a bound on
the remaining raw SHA queries. Fixed SHAKE reads cost no raw SHA call. -/
theorem recordPrefixFrom_fixedShake_budget {A : Type} (P : OracleComp MixedPublicReads A)
    (q : Nat) (budget : IsQueryBoundP P prefixHashQuery q) (shake : ByteArray → Prefix128)
    (log : List PrefixHashRead) :
    IsQueryBoundP (fixedMixedShake shake (recordPrefixFrom P log)) rawShaQuery q := by
  induction P using OracleComp.inductionOn generalizing q log with
  | pure _ => simp [recordPrefixFrom, fixedMixedShake]
  | query_bind t cont ih =>
    rw [isQueryBoundP_query_bind_iff] at budget
    rw [recordPrefixFrom_query]
    rcases t with (n | k) | k
    · simp only [fixedMixedShake, simulateQ_bind, simulateQ_spec_query, Signing.ReplayAuxiliary.resolve,
        isQueryBoundP_query_bind_iff]
      refine ⟨Or.inl (by simp [rawShaQuery]), fun r => ?_⟩
      exact ih r q (budget.2 r) log
    · simp only [fixedMixedShake, simulateQ_bind, simulateQ_spec_query, Signing.ReplayAuxiliary.resolve,
        isQueryBoundP_query_bind_iff]
      refine ⟨Or.inr (budget.1.resolve_left (by simp [prefixHashQuery])), fun r => ?_⟩
      exact ih r (q - 1) (budget.2 r) (.sha k r :: log)
    · simp only [fixedMixedShake, simulateQ_bind, simulateQ_spec_query, Signing.ReplayAuxiliary.resolve, pure_bind]
      exact (ih (shake k) (q - 1) (budget.2 (shake k)) (.shake k (shake k) :: log)).mono (Nat.sub_le _ _)

theorem runMixedPublic_le_of_fixedShake {A : Type} (P : OracleComp MixedPublicReads A)
    (initial : Cache) (bad : A → Prop) (b : ℝ≥0∞)
    (each : ∀ shake, Pr{let z ← runPublic (fixedMixedShake shake P) initial}[bad z.1] ≤ b) :
    Pr{let z ← runMixedPublic P initial}[bad z] ≤ b := by
  obtain ⟨footprint, law⟩ := mixedPublic_lazyShakeLaw P initial
  rw [← (law footprint (fun _ h => h)).prEvent_eq bad]
  refine prEvent_bind_le_of_forall_le _ _ _ fun ext => ?_
  refine prEvent_bind_le_of_forall_le _ _ _ fun words => ?_
  rw [prEvent_map]
  exact each (joinedShake (exteriorShakeTable footprint ext) words)

/-- Execute one adaptive prefix and one dependent suffix on the same mixed
table. Expose both completed logs for the two different pin tests. -/
def recordPrefixAndRun {A B : Type} (setup : OracleComp MixedPublicReads A)
    (suffix : A → OracleComp MixedPublicReads B) :
    OracleComp MixedPublicReads (A × B × List PrefixHashRead × List PrefixHashRead) := do
  let (a, before) ← recordPrefix setup
  let (b, after) ← recordPrefixFrom (suffix a) before
  pure (a, b, before, after)

/-- Any fresh SHA answer after the cut that hits a bounded set decoded
from the prefix costs one uniform point mass per target per later call. -/
theorem recordPrefixAndRun_digestTargets_le {A B : Type} (setup : OracleComp MixedPublicReads A)
    (suffix : A → OracleComp MixedPublicReads B) (targets : List PrefixHashRead → Finset BindingDigest)
    (perQuery qPrefix qPost : Nat)
    (card : ∀ reads, (targets reads).card ≤ perQuery * reads.length)
    (prefixBudget : IsQueryBoundP setup prefixHashQuery qPrefix)
    (postBudget : ∀ a, IsQueryBoundP (suffix a) prefixHashQuery qPost) :
    Pr{let z ← runMixedPublic (recordPrefixAndRun setup suffix) (fun _ => none)}[
      NewPrefixDigest (fun k => PrefixHashRead.shaAt k z.2.2.1)
        (fun k => PrefixHashRead.shaAt k z.2.2.2) (targets z.2.2.1)] ≤
      (qPost : ℝ≥0∞) * (((perQuery * qPrefix : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
  apply runMixedPublic_le_of_fixedShake
  intro shake
  unfold recordPrefixAndRun
  rw [rawRun_bindFixed]
  apply prEvent_bind_le_of_forall_le_of_support
  rintro ⟨⟨a, reads⟩, table⟩ supported
  have pre := recordPrefixFrom_sha_sound setup shake [] (fun _ => none) (by intro k; rfl) supported
  have nReads := recordPrefix_length setup qPrefix prefixBudget pre.1
  have nTargets := (card reads).trans (Nat.mul_le_mul_left perQuery nReads)
  let program := fixedMixedShake shake (recordPrefixFrom (suffix a) reads)
  have fresh := newPrefixDigest_le program qPost
    (recordPrefixFrom_fixedShake_budget (suffix a) qPost (postBudget a) shake reads) table
      (targets reads)
  rw [rawRun_bindFixed]
  simp only [fixedMixedShake, simulateQ_pure, runPublic, StateT.run_pure]
  let project (out : (B × List PrefixHashRead) × Cache) := ((a, out.1.1, reads, out.1.2), out.2)
  change Pr{let z ← runPublic program table >>= pure ∘ project}[
    NewPrefixDigest (fun k => PrefixHashRead.shaAt k z.1.2.2.1)
      (fun k => PrefixHashRead.shaAt k z.1.2.2.2) (targets z.1.2.2.1)] ≤ _
  rw [← map_eq_bind_pure_comp, prEvent_map]
  refine (prEvent_mono_of_support _ _ _ (fun z hz bad => ?_)).trans
    (fresh.trans (mul_le_mul' le_rfl (ENNReal.div_le_div_right (Nat.cast_le.mpr nTargets) _)))
  obtain ⟨k, d, wasEmpty, assigned, wanted⟩ := bad
  have post := recordPrefixFrom_sha_sound (suffix a) shake reads table pre.2 hz
  exact ⟨k, d, (pre.2 k).symm.trans wasEmpty, (post.2 k).symm.trans assigned, wanted⟩

/-- Two targets per prefix read suffice for BBS and the typed binding-root
and SHAKE addresses in the basic experiment. -/
theorem recordPrefixAndRun_newDigest_le {A B : Type} (setup : OracleComp MixedPublicReads A)
    (suffix : A → OracleComp MixedPublicReads B) (limbs reps qPrefix qPost : Nat)
    (prefixBudget : IsQueryBoundP setup prefixHashQuery qPrefix)
    (postBudget : ∀ a, IsQueryBoundP (suffix a) prefixHashQuery qPost) :
    Pr{let z ← runMixedPublic (recordPrefixAndRun setup suffix) (fun _ => none)}[
      NewPrefixDigest (fun k => PrefixHashRead.shaAt k z.2.2.1)
        (fun k => PrefixHashRead.shaAt k z.2.2.2) (prefixDigestTargets limbs reps z.2.2.1)] ≤
      (qPost : ℝ≥0∞) * (((2 * qPrefix : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) :=
  recordPrefixAndRun_digestTargets_le setup suffix (prefixDigestTargets limbs reps) 2 qPrefix qPost
    (prefixDigestTargets_card limbs reps) prefixBudget postBudget

end DeviceBinding.AnonymousEnrollment
