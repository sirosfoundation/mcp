-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaAdaptive
import VCVio.OracleComp.SimSemantics.StateT.StateSeparating

/-! # Cumulative programming in an adaptive public SHA/XMD schedule -/

namespace DeviceBinding.SharedShaXmd

open OracleComp OracleSpec ENNReal MeasureTheory

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

/-- Each designated XMD operation follows public SHA work and a late message
sample. The stage can choose its DST and carry all observable outcomes forward.
The stage index counts the designated calls remaining after the current call. -/
structure Schedule (State Obs Out : Type) where
  observe : ℕ → State → OracleComp Raw Obs
  payload : ℕ → Obs → ProbComp ByteArray
  dst : ℕ → Obs → ByteArray
  advance : ℕ → Obs → ByteArray → Option Word48 → State
  finish : State → OracleComp Raw Out

/-- Build a schedule whose designated calls are the profile's registered BBS,
date and pseudonym scalar queries. The continuation receives the actual
scalar projection rather than the unprojected XMD word. -/
def Schedule.registeredScalars {State Obs Out : Type}
    (observe : ℕ → State → OracleComp Raw Obs) (payload : ℕ → Obs → ProbComp ByteArray)
    (slot : ℕ → Obs → Fin 3) (advance : ℕ → Obs → ByteArray → Option Nat → State)
    (finish : State → OracleComp Raw Out) : Schedule State Obs Out where
  observe := observe
  payload := payload
  dst i obs := mixedScalarDST (slot i obs)
  advance i obs text ans := advance i obs text (ans.map (bbsScalarView ∘ toFieldWord))
  finish := finish

/-- The guarded target mode attempts every designated call. The fresh-only
mode runs ordinary public XMD when the b0 cell already exists. -/
inductive ProgrammingMode where
  | ordinary
  | guardedTarget
  | freshOnly

private noncomputable def expansionMode (mode : ProgrammingMode) (table : Cache) (text dst : ByteArray) :
    ProbComp ExpansionResult :=
  match mode with
  | .ordinary => lazyExpansion table text dst
  | .guardedTarget => ($ᵗ Word48) >>= programTarget table text dst
  | .freshOnly =>
      if table (b0Key text dst) = none then ($ᵗ Word48) >>= programTarget table text dst
      else lazyExpansion table text dst

private noncomputable def runStage {State Obs Out : Type} (s : Schedule State Obs Out)
    (mode : ProgrammingMode) (i : ℕ) (state : State) (table : Cache) : ProbComp (State × Cache) := do
  let (obs, table) ← runPublic (s.observe i state) table
  let text ← s.payload i obs
  let z ← expansionMode mode table text (s.dst i obs)
  pure (s.advance i obs text z.1, z.2)

/-- Run all designated operations as public XMD or as uniform targets with
consistent raw programming. Both modes keep one common table throughout. -/
noncomputable def runSchedule {State Obs Out : Type} (s : Schedule State Obs Out) (mode : ProgrammingMode) :
    ℕ → State → Cache → ProbComp (Out × Cache)
  | 0, state, table => runPublic (s.finish state) table
  | n + 1, state, table =>
      runStage s mode n state table >>= fun z => runSchedule s mode n z.1 z.2

/-- The ordinary schedule as a single public oracle client. Each XMD call
expands to the raw SHA reads and reuses the table of all other calls. -/
def publicSchedule {State Obs Out : Type} (s : Schedule State Obs Out) : ℕ → State → OracleComp Raw Out
  | 0, state => s.finish state
  | n + 1, state => do
      let obs ← s.observe n state
      let text ← liftM (s.payload n obs)
      let answer ← expand text (s.dst n obs)
      publicSchedule s n (s.advance n obs text (some answer))

private theorem runPublic_bind {A B : Type} (oa : OracleComp Raw A) (f : A → OracleComp Raw B)
    (table : Cache) : runPublic (oa >>= f) table =
      (runPublic oa table >>= fun z => runPublic (f z.1) z.2) := by
  simp only [runPublic, simulateQ_bind, StateT.run_bind]

private theorem runPublic_liftProb {A : Type} (draw : ProbComp A) (table : Cache) :
    runPublic (liftM draw : OracleComp Raw A) table = (fun a => (a, table)) <$> draw := by
  unfold runPublic
  rw [← OracleComp.liftComp_eq_liftM]
  apply QueryImpl.Stateful.simulateQ_liftComp_run_of_query
  intro t σ
  rw [OracleComp.liftComp_query]
  change (simulateQ (Signing.Table.impl (fun _ => $ᵗ BindingDigest))
    (liftM (Raw.query (.inl t)) : OracleComp Raw (unifSpec.Range t))).run σ = _
  rw [simulateQ_spec_query]
  simp [Signing.Table.impl, StateT.run_lift]

/-- The ordinary schedule is exactly the execution of the single public
client, with the final shared SHA cache retained. -/
theorem runSchedule_ordinary_eq {State Obs Out : Type} (s : Schedule State Obs Out)
    (n : ℕ) (state : State) (table : Cache) :
    runSchedule s .ordinary n state table = runPublic (publicSchedule s n state) table := by
  induction n generalizing state table with
  | zero => rfl
  | succ n ih =>
      have h (c : Cache) (text dst : ByteArray) : lazyExpansion c text dst =
          (fun z => (some z.1, z.2)) <$> runPublic (expand text dst) c := rfl
      simp only [runSchedule, runStage, expansionMode, publicSchedule, runPublic_bind, runPublic_liftProb,
        h, bind_map_left, bind_assoc, pure_bind, ih]

/-- One step's charge for a cache covered by m addresses and a message with
point mass at most β. -/
noncomputable def stageLoss (m : ℕ) (β : ℝ≥0∞) : ℝ≥0∞ :=
  (m : ℝ≥0∞) * β + 2 * (m : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹

/-- The j-th step uses the initial cover, the preceding writes, and the raw
query budgets of the prefixes that have already run. -/
noncomputable def scheduleLoss (q : ℕ) (β : ℝ≥0∞) : ℕ → ℕ → ℝ≥0∞
  | 0, _ => 0
  | n + 1, m => stageLoss (m + q) β + scheduleLoss q β n (m + q + 3)

/-- The cumulative charge at stage j uses j preceding prefixes and writes,
then the current prefix's raw-query budget. -/
theorem scheduleLoss_eq_sum (q : ℕ) (β : ℝ≥0∞) (n m : ℕ) :
    scheduleLoss q β n m = ∑ j ∈ Finset.range n, stageLoss (m + j * (q + 3) + q) β := by
  induction n generalizing m with
  | zero => simp [scheduleLoss]
  | succ n ih =>
      rw [scheduleLoss, ih, Finset.sum_range_succ']
      simp only [zero_mul, Nat.add_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Nat.succ_mul]
      congr 1
      omega

private theorem stageLoss_mono {m m' : ℕ} (hm : m ≤ m') (β : ℝ≥0∞) : stageLoss m β ≤ stageLoss m' β := by
  have h : (m : ℝ≥0∞) ≤ (m' : ℝ≥0∞) := by exact_mod_cast hm
  exact add_le_add (mul_le_mul' h le_rfl) (mul_le_mul' (mul_le_mul' le_rfl h) le_rfl)

private theorem scheduleLoss_mono (q : ℕ) (β : ℝ≥0∞) (n : ℕ) {m m' : ℕ} (hm : m ≤ m') :
    scheduleLoss q β n m ≤ scheduleLoss q β n m' := by
  induction n generalizing m m' with
  | zero => rfl
  | succ n ih =>
      unfold scheduleLoss
      exact add_le_add (stageLoss_mono (by omega) β) (ih (by omega))

/-- A simpler bound using the largest possible table at any programmed call. -/
theorem scheduleLoss_le (q : ℕ) (β : ℝ≥0∞) (n m : ℕ) :
    scheduleLoss q β n m ≤
      (n : ℝ≥0∞) * ((m + n * (q + 3) : ℕ) : ℝ≥0∞) * (β + 2 * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
  rw [scheduleLoss_eq_sum]
  calc
    _ ≤ ∑ j ∈ Finset.range n, stageLoss (m + n * (q + 3)) β := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      have h := Nat.mul_le_mul_right (q + 3) hj'
      rw [Nat.succ_mul] at h
      exact stageLoss_mono (by omega) β
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, stageLoss]
      ring

private theorem expansionMode_cover (mode : ProgrammingMode) (table : Cache) (text dst : ByteArray)
    (keys : Finset ByteArray) (hc : Covers keys table) {z : ExpansionResult}
    (hz : z ∈ support (expansionMode mode table text dst)) :
    ∃ seen : Finset ByteArray, seen.card ≤ keys.card + 3 ∧ Covers seen z.2 := by
  have targetCover (hz : z ∈ support (($ᵗ Word48) >>= programTarget table text dst)) :
      ∃ seen : Finset ByteArray, seen.card ≤ keys.card + 3 ∧ Covers seen z.2 := by
    rw [mem_support_bind_iff] at hz
    obtain ⟨w, _, hz⟩ := hz
    exact programTarget_cover table text dst w keys hc hz
  cases mode with
  | ordinary => exact lazyExpansion_cover table text dst keys hc hz
  | guardedTarget => exact targetCover hz
  | freshOnly =>
      simp only [expansionMode] at hz
      split at hz
      · exact targetCover hz
      · exact lazyExpansion_cover table text dst keys hc hz

private theorem runStage_cover {State Obs Out : Type} (s : Schedule State Obs Out)
    (mode : ProgrammingMode) (i : ℕ) (state : State) (table : Cache) (keys : Finset ByteArray) (hc : Covers keys table)
    (q : ℕ) (hq : IsQueryBoundP (s.observe i state) (· matches .inr _) q) {z : State × Cache}
    (hz : z ∈ support (runStage s mode i state table)) :
    ∃ seen : Finset ByteArray, seen.card ≤ keys.card + q + 3 ∧ Covers seen z.2 := by
  simp only [runStage, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨first, hfirst, text, _, r, hr, rfl⟩ := hz
  obtain ⟨prior, hp, hc⟩ := runPublic_cover (s.observe i state) table keys hc q hq first hfirst
  obtain ⟨seen, hs, hcov⟩ := expansionMode_cover mode first.2 text (s.dst i first.1) prior hc hr
  exact ⟨seen, by omega, hcov⟩

private theorem bind_bind_tv_of_support {A B : Type} [MeasurableSpace A] [DiscreteMeasurableSpace A]
    [MeasurableSpace B] (draw : ProbComp A) (f g : A → ProbComp B) (ε : ℝ≥0∞)
    (h : ∀ a ∈ support draw, measureETVDist (f a) (g a) ≤ ε) :
    measureETVDist (draw >>= f) (draw >>= g) ≤ ε := by
  have he := measureETVDist_bind_bind_le_lintegral draw f g Measurable.of_discrete Measurable.of_discrete
    (fun _ => ε) (ae_evalDist_of_forall_mem_support draw h)
  simpa using he

private theorem runStage_target_tv {State Obs Out : Type} (s : Schedule State Obs Out)
    (i : ℕ) (state : State) (table : Cache) (keys : Finset ByteArray) (hc : Covers keys table)
    (q : ℕ) (hq : IsQueryBoundP (s.observe i state) (· matches .inr _) q) (β : ℝ≥0∞)
    (hpoint : ∀ obs text, Pr{let x ← s.payload i obs}[x = text] ≤ β) :
    letI : MeasurableSpace (State × Cache) := ⊤
    measureETVDist (runStage s .ordinary i state table) (runStage s .guardedTarget i state table) ≤
      stageLoss (keys.card + q) β := by
  let : MeasurableSpace (State × Cache) := ⊤
  let : MeasurableSpace (Obs × Cache) := ⊤
  unfold runStage
  apply bind_bind_tv_of_support
  intro first hfirst
  obtain ⟨seen, hseen, hc⟩ := runPublic_cover (s.observe i state) table keys hc q hq first hfirst
  let next := fun text (z : ExpansionResult) => (pure (s.advance i first.1 text z.1, z.2) : ProbComp (State × Cache))
  have he := sampledPayload_target_tv first.2 seen hc (s.dst i first.1) (s.payload i first.1)
    β (hpoint first.1) next
  have hcast : measureETVDist
      (s.payload i first.1 >>= fun text => expansionMode .ordinary first.2 text (s.dst i first.1) >>= next text)
      (s.payload i first.1 >>= fun text => expansionMode .guardedTarget first.2 text (s.dst i first.1) >>= next text) ≤
      stageLoss seen.card β := he
  exact hcast.trans (stageLoss_mono hseen β)

private theorem runStage_fresh_tv {State Obs Out : Type} (s : Schedule State Obs Out)
    (i : ℕ) (state : State) (table : Cache) (keys : Finset ByteArray) (hc : Covers keys table)
    (q : ℕ) (hq : IsQueryBoundP (s.observe i state) (· matches .inr _) q) :
    letI : MeasurableSpace (State × Cache) := ⊤
    measureETVDist (runStage s .ordinary i state table) (runStage s .freshOnly i state table) ≤
      stageLoss (keys.card + q) 0 := by
  let : MeasurableSpace (State × Cache) := ⊤
  let : MeasurableSpace (Obs × Cache) := ⊤
  let : MeasurableSpace ByteArray := ⊤
  unfold runStage
  apply bind_bind_tv_of_support
  intro first hfirst
  obtain ⟨seen, hseen, hc⟩ := runPublic_cover (s.observe i state) table keys hc q hq first hfirst
  apply bind_bind_tv_of_support
  intro text _
  let next := fun z : ExpansionResult => (pure (s.advance i first.1 text z.1, z.2) : ProbComp (State × Cache))
  change measureETVDist (expansionMode .ordinary first.2 text (s.dst i first.1) >>= next)
    (expansionMode .freshOnly first.2 text (s.dst i first.1) >>= next) ≤ _
  by_cases hf : first.2 (b0Key text (s.dst i first.1)) = none
  · have he := lazyExpansion_target_context_tv first.2 text (s.dst i first.1) seen hc hf next
    have hb : measureETVDist (expansionMode .ordinary first.2 text (s.dst i first.1) >>= next)
        (expansionMode .freshOnly first.2 text (s.dst i first.1) >>= next) ≤ stageLoss seen.card 0 := by
      simpa only [expansionMode, ite_eq_left hf, stageLoss, mul_zero, zero_add] using he
    exact hb.trans (stageLoss_mono hseen 0)
  · simp only [expansionMode, ite_eq_right hf, measureETVDist_self, zero_le]

private theorem runSchedule_replace_tv {State Obs Out : Type} (s : Schedule State Obs Out)
    (mode : ProgrammingMode) (q : ℕ)
    (hq : ∀ i state, IsQueryBoundP (s.observe i state) (· matches .inr _) q) (β : ℝ≥0∞)
    (hstep : ∀ i state table keys, Covers keys table →
      letI : MeasurableSpace (State × Cache) := ⊤
      measureETVDist (runStage s .ordinary i state table) (runStage s mode i state table) ≤
        stageLoss (keys.card + q) β)
    (n : ℕ) (state : State) (table : Cache) (keys : Finset ByteArray) (hc : Covers keys table) :
    letI : MeasurableSpace (Out × Cache) := ⊤
    measureETVDist (runSchedule s .ordinary n state table) (runSchedule s mode n state table) ≤
      scheduleLoss q β n keys.card := by
  let : MeasurableSpace (Out × Cache) := ⊤
  induction n generalizing state table keys with
  | zero => simp [runSchedule, scheduleLoss]
  | succ n ih =>
      let : MeasurableSpace (State × Cache) := ⊤
      let old := runStage s .ordinary n state table
      let new := runStage s mode n state table
      let restOld := fun z : State × Cache => runSchedule s .ordinary n z.1 z.2
      let restNew := fun z : State × Cache => runSchedule s mode n z.1 z.2
      change measureETVDist (old >>= restOld) (new >>= restNew) ≤
        stageLoss (keys.card + q) β + scheduleLoss q β n (keys.card + q + 3)
      refine (measureETVDist_triangle _ (new >>= restOld) _).trans (add_le_add ?_ ?_)
      · exact (measureETVDist_bind_le old new restOld Measurable.of_discrete).trans
          (hstep n state table keys hc)
      · apply bind_bind_tv_of_support
        intro z hz
        obtain ⟨seen, hs, hc⟩ := runStage_cover s mode n state table keys hc q (hq n state) hz
        exact (ih z.1 z.2 seen hc).trans (scheduleLoss_mono q β n hs)

/-- Cumulative adaptive replacement of all designated XMD operations. `q`
bounds each public prefix's raw queries and β bounds each conditional late
message draw. Both runs keep the full raw table in their final output. -/
theorem runSchedule_tv {State Obs Out : Type} (s : Schedule State Obs Out) (q : ℕ)
    (hq : ∀ i state, IsQueryBoundP (s.observe i state) (· matches .inr _) q) (β : ℝ≥0∞)
    (hpoint : ∀ i obs text, Pr{let x ← s.payload i obs}[x = text] ≤ β)
    (n : ℕ) (state : State) (table : Cache) (keys : Finset ByteArray) (hc : Covers keys table) :
    letI : MeasurableSpace (Out × Cache) := ⊤
    measureETVDist (runSchedule s .ordinary n state table) (runSchedule s .guardedTarget n state table) ≤
      scheduleLoss q β n keys.card :=
  runSchedule_replace_tv s .guardedTarget q hq β
    (fun i st σ ks hs => runStage_target_tv s i st σ ks hs q (hq i st) β (hpoint i)) n state table keys hc

/-- Program only unseen b0 cells, using the ordinary shared computation on a
prequeried or repeated input. This policy needs only the raw query budget. -/
theorem runSchedule_fresh_tv {State Obs Out : Type} (s : Schedule State Obs Out) (q : ℕ)
    (hq : ∀ i state, IsQueryBoundP (s.observe i state) (· matches .inr _) q)
    (n : ℕ) (state : State) (table : Cache) (keys : Finset ByteArray) (hc : Covers keys table) :
    letI : MeasurableSpace (Out × Cache) := ⊤
    measureETVDist (runSchedule s .ordinary n state table) (runSchedule s .freshOnly n state table) ≤
      scheduleLoss q 0 n keys.card :=
  runSchedule_replace_tv s .freshOnly q hq 0
    (fun i st σ ks hs => runStage_fresh_tv s i st σ ks hs q (hq i st)) n state table keys hc

/-- Transfer a public-client success event to the fresh-only programmed
experiment while keeping the final raw cache available to the event. -/
theorem publicSchedule_pr_le_fresh {State Obs Out : Type} (s : Schedule State Obs Out) (q : ℕ)
    (hq : ∀ i state, IsQueryBoundP (s.observe i state) (· matches .inr _) q)
    (n : ℕ) (state : State) (table : Cache) (keys : Finset ByteArray) (hc : Covers keys table)
    (win : Out × Cache → Prop) :
    Pr{let z ← runPublic (publicSchedule s n state) table}[win z] ≤
      Pr{let z ← runSchedule s .freshOnly n state table}[win z] + scheduleLoss q 0 n keys.card := by
  let : MeasurableSpace (Out × Cache) := ⊤
  rw [← runSchedule_ordinary_eq]
  exact (prEvent_le_prEvent_add_measureETVDist _ _ win Measurable.of_discrete).trans
    (add_le_add le_rfl (runSchedule_fresh_tv s q hq n state table keys hc))

end DeviceBinding.SharedShaXmd
