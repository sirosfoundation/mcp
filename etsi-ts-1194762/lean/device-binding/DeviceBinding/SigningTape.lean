-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningStarSchedule
import DeviceBinding.SigningTableLive
import VCVio.OracleComp.SimSemantics.StateT.Basic

/-! # Transporting the private tape through a signing schedule

A complete pass uses the existing fixed-tape coin handler and forwards its addressed
signing queries. The caller's own random choices are fresh. The private tape persists
across passes, and its cursor starts at the beginning of each pass.
-/

namespace DeviceBinding.Signing

open OracleComp OracleSpec Rewinding

variable {K V Q A B : Type}

private theorem simulateQ_fixed_liftCoins (tab : K → V) (oa : ProbComp A) :
    simulateQ (Table.fixed tab) (liftComp oa (Table.Spec K V)) = oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind n next ih =>
    rw [liftComp_bind, liftComp_liftM_query, simulateQ_bind]
    change simulateQ (Table.fixed tab) (liftM ((Table.Spec K V).query (.inl n))) >>= _ = _
    rw [simulateQ_spec_query]
    exact bind_congr ih

/-- Interpret the private coins of a pass while relaying all addressed replies. -/
def fixedTapePassImpl : QueryImpl (Table.Spec K V)
    (StateT (fixedTape.World × fixedTape.Cursor) (OracleComp (Table.Spec K V)))
  | .inl n => fun st => liftComp ((fixedTape.answer n).run st) (Table.Spec K V)
  | .inr key => StateT.lift ((Table.Spec K V).query (.inr key))

private theorem fixedTapePassImpl_fixed (tab : K → V) (oa : OracleComp (Table.Spec K V) A)
    (st : fixedTape.World × fixedTape.Cursor) :
    simulateQ (Table.fixed tab) ((simulateQ fixedTapePassImpl oa).run st) =
      (simulateQ fixedTape.answer (simulateQ (Table.fixed tab) oa)).run st := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    cases t with
    | inl n =>
      change simulateQ (Table.fixed tab)
        (liftComp ((fixedTape.answer n).run st) (Table.Spec K V)) >>= _ = _
      rw [simulateQ_fixed_liftCoins]
      change _ = (simulateQ fixedTape.answer (liftM (unifSpec.query n))).run st >>= _
      rw [simulateQ_spec_query]
      exact bind_congr fun z => ih z.1 z.2
    | inr key =>
      change simulateQ (Table.fixed tab) ((StateT.lift ((Table.Spec K V).query (.inr key)) :
        StateT (fixedTape.World × fixedTape.Cursor) (OracleComp (Table.Spec K V)) V).run st) >>= _ = _
      rw [StateT.run_lift, simulateQ_bind, simulateQ_spec_query]
      simp only [Table.fixed, pure_bind, simulateQ_pure, StateT.run_pure]
      exact ih (tab key) st

/-- Perform one pass, resetting its private cursor and retaining its updated world. -/
def fixedTapePass (oa : OracleComp (Table.Spec K V) A) :
    StateT fixedTape.World (OracleComp (Table.Spec K V)) A := fun w =>
  (fun z => (z.1, z.2.1)) <$> (simulateQ fixedTapePassImpl oa).run (w, fixedTape.begin)

/-- The open pass uses exactly the standard fixed-tape handler under a fixed signing table. -/
theorem fixedTapePass_fixed (tab : K → V) (oa : OracleComp (Table.Spec K V) A)
    (w : fixedTape.World) :
    simulateQ (Table.fixed tab) ((fixedTapePass oa).run w) =
      (fun z => (z.1, z.2.1)) <$>
        (simulateQ fixedTape.answer (simulateQ (Table.fixed tab) oa)).run (w, fixedTape.begin) := by
  change simulateQ (Table.fixed tab) ((fun z => (z.1, z.2.1)) <$>
    (simulateQ fixedTapePassImpl oa).run (w, fixedTape.begin)) = _
  rw [simulateQ_map, fixedTapePassImpl_fixed]

private theorem fresh_cacheQuery {w : FixedTape.tapeSpec.QueryCache} {cursor : FixedTape.Cursor}
    (fresh : FixedTape.Fresh w cursor) (n : ℕ) (u : Fin (n + 1)) :
    FixedTape.Fresh (w.cacheQuery (n, cursor n) u) (FixedTape.advance cursor n) := by
  intro size index hindex
  have hne : (size, index) ≠ (n, cursor n) := by
    intro equal
    cases equal
    simp [FixedTape.advance] at hindex
  rw [QueryCache.cacheQuery_of_ne _ _ hne]
  apply fresh
  by_cases same : size = n
  · subst size
    simp only [FixedTape.advance, Function.update_self] at hindex
    omega
  · simpa only [FixedTape.advance, Function.update_of_ne same] using hindex

private theorem fixedTapePassImpl_fresh (oa : OracleComp (Table.Spec K V) A)
    (w : FixedTape.tapeSpec.QueryCache) (cursor : FixedTape.Cursor)
    (fresh : FixedTape.Fresh w cursor) : (simulateQ fixedTapePassImpl oa).run' (w, cursor) = oa := by
  induction oa using OracleComp.inductionOn generalizing w cursor with
  | pure _ => simp
  | query_bind t next ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_bind']
    cases t with
    | inl n =>
      change liftComp ((FixedTape.answer n).run (w, cursor)) (Table.Spec K V) >>= _ = _
      rw [FixedTape.answer_run, randomOracle.run_eq, fresh n (cursor n) le_rfl]
      simp only [liftComp_bind, liftComp_pure, map_bind, map_pure]
      refine (bind_assoc (m := OracleComp (Table.Spec K V)) _ _ _).trans ?_
      exact bind_congr fun u => ih u _ _ (fresh_cacheQuery fresh n u)
    | inr key =>
      change ((StateT.lift ((Table.Spec K V).query (.inr key)) :
        StateT (fixedTape.World × fixedTape.Cursor) (OracleComp (Table.Spec K V)) V).run (w, cursor) >>= _) = _
      rw [StateT.run_lift, bind_assoc]
      exact bind_congr fun v => ih v _ _ fresh

/-- The first pass has the ordinary open program law after forgetting its new private tape.
Addressed signing effects still occur at their original positions. -/
theorem fixedTapePass_empty (oa : OracleComp (Table.Spec K V) A) :
    (fixedTapePass oa).run' fixedTape.empty = oa := by
  rw [StateT.run'_eq]
  change Prod.fst <$> ((fun z => (z.1, z.2.1)) <$>
    (simulateQ fixedTapePassImpl oa).run (fixedTape.empty, fixedTape.begin)) = _
  simp only [Functor.map_map]
  exact fixedTapePassImpl_fresh oa _ _ (fun _ _ _ => rfl)

private theorem liftCoins_zero (oa : ProbComp A) :
    IsQueryBoundP (liftComp oa (Table.Spec K V)) (fun t => t.isRight = true) 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n next ih =>
    rw [liftComp_bind, liftComp_liftM_query, ← Nat.zero_add 0]
    have hCoin : IsQueryBoundP ((Table.Spec K V).query (.inl n) : OracleComp (Table.Spec K V) _)
        (fun t => t.isRight = true) 0 := (isQueryBoundP_query_iff _ _ 0).2 (by simp)
    exact isQueryBoundP_bind hCoin (fun a _ => ih a)

/-- A private-coin request does not touch the addressed reply table;
an addressed request is forwarded exactly once. -/
theorem fixedTapeStep_budget (t : (Table.Spec K V).Domain) (st : fixedTape.World × fixedTape.Cursor) :
    IsQueryBoundP ((fixedTapePassImpl (K := K) (V := V) t).run st) (fun u => u.isRight = true)
      (if t.isRight = true then 1 else 0) := by
  cases t with
  | inl n => exact liftCoins_zero ((fixedTape.answer n).run st)
  | inr key =>
    change IsQueryBoundP
      ((StateT.lift ((Table.Spec K V).query (.inr key)) :
        StateT (fixedTape.World × fixedTape.Cursor) (OracleComp (Table.Spec K V)) V).run st) _ 1
    rw [StateT.run_lift, ← Nat.add_zero 1]
    exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
      (fun a _ => isQueryBoundP_pure _ _ _)

/-- Freezing the private tape relays at most the ordinary per-pass budget of addressed replies. -/
theorem fixedTapePass_budget (oa : OracleComp (Table.Spec K V) A) (w : fixedTape.World) (per : ℕ)
    (hBound : IsQueryBoundP oa (fun t => t.isRight = true) per) :
    IsQueryBoundP ((fixedTapePass oa).run w) (fun t => t.isRight = true) per := by
  change IsQueryBoundP
    ((fun z => (z.1, z.2.1)) <$> (simulateQ fixedTapePassImpl oa).run (w, fixedTape.begin)) _ per
  rw [isQueryBoundP_map_iff]
  apply IsQueryBoundP.simulateQ_run_StateT_of_step hBound
  exact fixedTapeStep_budget

/-- Draw a fresh algorithm coin without reading or updating the private tape. -/
def fixedTapeSchedulerCoin (n : ℕ) :
    StateT fixedTape.World (OracleComp (Table.Spec K V)) (Fin (n + 1)) :=
  StateT.lift ((Table.Spec K V).query (.inl n))

/-- Count each complete pass, including the original pass and rejected alternatives. -/
def countedFixedTapePass (openPass : Q → OracleComp (Table.Spec K V) A) :
    QueryImpl (unifSpec + rerunSpec Q A) (StateT (fixedTape.World × ℕ) (OracleComp (Table.Spec K V)))
  | .inl n => StateT.lift ((Table.Spec K V).query (.inl n))
  | .inr q => fun (w, count) =>
    (fun z => (z.1, z.2, count + 1)) <$> (fixedTapePass (openPass q)).run w

private theorem countedFixedTapePass_fixed (tab : K → V)
    (openPass : Q → OracleComp (Table.Spec K V) A) (t : ℕ ⊕ Q) (st : fixedTape.World × ℕ) :
    simulateQ (Table.fixed tab) ((countedFixedTapePass openPass t).run st) =
      (((coins (S := fixedTape.World × ℕ)) +
        fixedTape.rerun (fun q => simulateQ (Table.fixed tab) (openPass q))) t).run st := by
  cases t with
  | inl n =>
    simp [countedFixedTapePass, StateT.run_lift, coins, Table.fixed]
  | inr q =>
    obtain ⟨w, count⟩ := st
    change simulateQ (Table.fixed tab) ((fun z => (z.1, z.2, count + 1)) <$>
      (fixedTapePass (openPass q)).run w) = _
    rw [simulateQ_map, fixedTapePass_fixed, Functor.map_map]
    rfl

/-- The complete open schedule uses one shared tape and returns Star's actual pass count. -/
def fixedTapeSchedule (openPass : Q → OracleComp (Table.Spec K V) A)
    (alg : OracleComp (unifSpec + rerunSpec Q A) B) : OracleComp (Table.Spec K V) (B × ℕ) :=
  (fun z => (z.1, z.2.2)) <$> (simulateQ (countedFixedTapePass openPass) alg).run (fixedTape.empty, 0)

/-- Specializing the addressed replies preserves the exact output and count of `fixedTape.attempt`. -/
theorem fixedTapeSchedule_fixed (tab : K → V) (openPass : Q → OracleComp (Table.Spec K V) A)
    (alg : OracleComp (unifSpec + rerunSpec Q A) B) :
    simulateQ (Table.fixed tab) (fixedTapeSchedule openPass alg) =
      fixedTape.attempt (fun q => simulateQ (Table.fixed tab) (openPass q)) alg := by
  rw [fixedTapeSchedule, simulateQ_map, ResetPolicy.attempt]
  congr 1
  exact simulateQ_StateT_compose _ _ _ (countedFixedTapePass_fixed tab openPass) _ _

private theorem countedFixedTapePass_callbacks (openPass : Q → OracleComp (Table.Spec K V) A)
    (alg : OracleComp (unifSpec + rerunSpec Q A) B) (count : ℕ) (w : fixedTape.World) :
    ((simulateQ (countLookupCallbacks fixedTapeSchedulerCoin (fixedTapePass ∘ openPass)) alg).run count).run w =
      (fun z => ((z.1, z.2.2), z.2.1)) <$> (simulateQ (countedFixedTapePass openPass) alg).run (w, count) := by
  induction alg using OracleComp.inductionOn generalizing count w with
  | pure b => simp
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    cases t with
    | inl n =>
      change (((fun a => (a, count)) <$> fixedTapeSchedulerCoin (K := K) (V := V) n).run w >>= _) =
        ((StateT.lift ((Table.Spec K V).query (.inl n)) :
          StateT (fixedTape.World × ℕ) (OracleComp (Table.Spec K V)) (Fin (n + 1))).run (w, count) >>= _)
      simp only [fixedTapeSchedulerCoin, StateT.run_map, StateT.run_lift,
        map_bind, map_pure, bind_assoc, pure_bind]
      exact bind_congr fun a => ih a count w
    | inr q =>
      change (((fun a => (a, count + 1)) <$> fixedTapePass (openPass q)).run w >>= _) =
        (((fun z => (z.1, z.2, count + 1)) <$> (fixedTapePass (openPass q)).run w) >>= _)
      simp only [StateT.run_map]
      have h₁ := bind_map_left (m := OracleComp (Table.Spec K V))
        (fun (z : A × fixedTape.World) => ((z.1, count + 1), z.2)) ((fixedTapePass (openPass q)).run w)
        (fun p => ((simulateQ (countLookupCallbacks fixedTapeSchedulerCoin (fixedTapePass ∘ openPass))
          (next p.1.1)).run p.1.2).run p.2)
      have h₂ := bind_map_left (m := OracleComp (Table.Spec K V))
        (fun (z : A × fixedTape.World) => (z.1, z.2, count + 1)) ((fixedTapePass (openPass q)).run w)
        (fun p => (fun z => ((z.1, z.2.2), z.2.1)) <$>
          (simulateQ (countedFixedTapePass openPass) (next p.1)).run p.2)
      refine h₁.trans (Eq.trans ?_ h₂.symm)
      exact bind_congr fun z => ih z.1 (count + 1) z.2

/-- Drive the same schedule with a bound on complete passes. The outer option reports
exhaustion. The same private world is threaded through all admitted callbacks. -/
def fixedTapeCallbackSchedule (openPass : Q → OracleComp (Table.Spec K V) A)
    (alg : OracleComp (unifSpec + rerunSpec Q A) B) (fuel : ℕ) :
    OracleComp (Table.Spec K V) (Option B × ℕ) :=
  (do
    let cursor ← lookupCursor fixedTapeSchedulerCoin alg
    runLookupCallbacks fixedTapeSchedulerCoin (fixedTapePass ∘ openPass) fuel cursor 0).run' fixedTape.empty

/-- With a sufficient horizon, the suspended callback schedule preserves the output and count. -/
theorem fixedTapeCallbackSchedule_eq (openPass : Q → OracleComp (Table.Spec K V) A)
    (alg : OracleComp (unifSpec + rerunSpec Q A) B) (fuel : ℕ)
    (hBound : IsQueryBoundP alg (fun t => t.isRight = true) fuel) :
    fixedTapeCallbackSchedule openPass alg fuel =
      (fun z => (some z.1, z.2)) <$> fixedTapeSchedule openPass alg := by
  rw [fixedTapeCallbackSchedule, runLookupCallbacks_eq _ _ _ _ _ hBound, StateT.run'_eq,
    StateT.run_map, countedFixedTapePass_callbacks]
  simp [fixedTapeSchedule, Functor.map_map]

end DeviceBinding.Signing
