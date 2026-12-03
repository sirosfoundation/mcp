-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningMemoFacts
import VCVio.OracleComp.EvalDist.Measure

/-! # Presampling randomized device responses across replays

A complete replay schedule may adapt to earlier replies. Presampling any finite
list of signing addresses preserves the law of every output of this schedule.
The response distribution may differ between messages and may include refusal.
The external signer's log can be recorded by the schedule on first visit. -/

namespace DeviceBinding.Signing.Table
open OracleComp OracleSpec

variable {K V O : Type} [DecidableEq K]
abbrev Spec (K V : Type) := unifSpec + (K →ₒ V)
abbrev Cache (K V : Type) := K → Option V

private def set (c : Cache K V) (key : K) (v : V) := Function.update c key (some v)

/-- Read the cached value at a signing address, drawing from its own distribution on a miss. -/
def impl (draw : K → ProbComp V) : QueryImpl (Spec K V) (StateT (Cache K V) ProbComp) :=
  fun t => match t with
    | .inl n => StateT.lift (liftM (unifSpec.query n))
    | .inr k => fun c => match c k with
      | some v => pure (v,c)
      | none => (fun v => (v,set c k v)) <$> draw k

/-- Output of an adaptive schedule. Its queries may include private random choices. -/
def run (draw : K → ProbComp V) (P : OracleComp (Spec K V) O) (c : Cache K V) : ProbComp O :=
  Prod.fst <$> (simulateQ (impl draw) P).run c

private theorem stepCoin (draw : K → ProbComp V) (n : Nat)
    (next : Fin (n+1) → OracleComp (Spec K V) O) (c : Cache K V) :
    run draw ((Spec K V).query (.inl n) >>= next) c =
      (liftM (unifSpec.query n) : ProbComp _) >>= fun v => run draw (next v) c := by
  simp [run, impl, StateT.run_bind, StateT.run_lift, map_bind]

private theorem stepHit (draw : K → ProbComp V) (k : K)
    (next : V → OracleComp (Spec K V) O) (c : Cache K V) (v : V) (h : c k = some v) :
    run draw ((Spec K V).query (.inr k) >>= next) c = run draw (next v) c := by
  have hh : ((impl draw (.inr k)).run c) = pure (v,c) := by
    change (match c k with | some u => pure (u,c) | none => (fun u => (u,set c k u)) <$> draw k) = _
    simp only [h]
  simp only [run, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, hh, pure_bind]

private theorem stepMiss (draw : K → ProbComp V) (k : K)
    (next : V → OracleComp (Spec K V) O) (c : Cache K V) (h : c k = none) :
    run draw ((Spec K V).query (.inr k) >>= next) c =
      draw k >>= fun v => run draw (next v) (set c k v) := by
  have hh : ((impl draw (.inr k)).run c) = (fun v => (v,set c k v)) <$> draw k := by
    change (match c k with | some u => pure (u,c) | none => (fun u => (u,set c k u)) <$> draw k) = _
    simp only [h]
  simp only [run, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, hh, map_bind, bind_map_left]

/-- Fill one previously unseen address before the first run. -/
theorem presampleOne (draw : K → ProbComp V) (P : OracleComp (Spec K V) O) (key : K) :
    ∀ c : Cache K V, c key = none →
      (draw key >>= fun v => run draw P (set c key v)) =ᵈ run draw P c := by
  induction P using OracleComp.inductionOn with
  | pure o =>
    intro c _
    simp only [run, simulateQ_pure, StateT.run_pure, map_pure]
    exact OracleComp.EvalDistEq.bind_const _ _
  | query_bind t next ih =>
    intro c h
    cases t with
    | inl n =>
      simp only [stepCoin]
      refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
      exact OracleComp.EvalDistEq.bind_congr_of_support _ fun v _ => ih v c h
    | inr k =>
      by_cases hkey : k = key
      · subst k
        rw [stepMiss _ _ _ _ h]
        apply OracleComp.EvalDistEq.bind_congr_of_support
        intro v _
        rw [stepHit draw key next (set c key v) v (by simp [set])]
      · cases hc : c k with
        | some a =>
          have hu (v : V) : set c key v k = some a := by simp [set, hkey, hc]
          simp only [stepHit _ _ _ _ _ hc, stepHit _ _ _ _ _ (hu _)]
          exact ih a c h
        | none =>
          have hu (v : V) : set c key v k = none := by simp [set, hkey, hc]
          simp only [stepMiss _ _ _ _ hc, stepMiss _ _ _ _ (hu _)]
          refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
          apply OracleComp.EvalDistEq.bind_congr_of_support
          intro v _
          have hNext := ih v (set c k v) (by simp [set, Ne.symm hkey, h])
          simpa only [set, Function.update_comm hkey] using hNext

/-- Fill a finite address set, preserving earlier values and skipping duplicates. -/
def prefill (draw : K → ProbComp V) : List K → Cache K V → ProbComp (Cache K V)
  | [], c => pure c
  | k :: ks, c => match c k with
    | some _ => prefill draw ks c
    | none => draw k >>= fun v => prefill draw ks (set c k v)

/-- Eager presampling agrees with lazy signing for arbitrary adaptive schedules and address lists. -/
theorem presample (draw : K → ProbComp V) (P : OracleComp (Spec K V) O)
    (keys : List K) (c : Cache K V) :
    (prefill draw keys c >>= run draw P) =ᵈ run draw P c := by
  induction keys generalizing c with
  | nil => simp [prefill]
  | cons k ks ih =>
    cases h : c k with
    | some a => simpa [prefill, h] using ih c
    | none =>
      simp only [prefill, h, bind_assoc]
      exact (OracleComp.EvalDistEq.bind_congr_of_support _ (fun v _ => ih (set c k v))).trans
        (presampleOne draw P k c h)

/-- The prefilled cache defines the fixed answers for the presentation prover. -/
def fixed (table : K → V) : QueryImpl (Spec K V) ProbComp :=
  fun t => match t with
    | .inl n => liftM (unifSpec.query n)
    | .inr k => pure (table k)

/-- Whether a query addresses a signing cell outside the presampled set. -/
def outside (keys : List K) : Nat ⊕ K → Bool
  | .inl _ => false
  | .inr k => decide (k ∉ keys)

/-- In a filled cache every covered request is answered from the fixed function. -/
private theorem runReady (draw : K → ProbComp V) (P : OracleComp (Spec K V) O)
    (keys : List K) (c : Cache K V) (fallback : V)
    (ready : ∀ k ∈ keys, ∃ v, c k = some v)
    (hq : IsQueryBoundP P (fun t => outside keys t = true) 0) :
    run draw P c = simulateQ (fixed (fun k => (c k).getD fallback)) P := by
  induction P using OracleComp.inductionOn with
  | pure o => simp [run]
  | query_bind t next ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    have ok := hq.1.resolve_right (by omega)
    cases t with
    | inl n =>
      rw [stepCoin, simulateQ_bind, simulateQ_spec_query]
      apply bind_congr
      exact fun v => ih v (hq.2 v)
    | inr k =>
      have hk : k ∈ keys := by simpa [outside] using ok
      obtain ⟨v,hv⟩ := ready k hk
      rw [stepHit _ _ _ _ _ hv, simulateQ_bind, simulateQ_spec_query]
      simp only [fixed, hv, Option.getD_some, pure_bind]
      exact ih v (by simpa only [Nat.zero_sub, ite_self] using hq.2 v)

private theorem filled (draw : K → ProbComp V) (keys : List K) (c out : Cache K V)
    (ho : out ∈ support (prefill draw keys c)) :
    ∀ k, (k ∈ keys ∨ ∃ v, c k = some v) → ∃ v, out k = some v := by
  induction keys generalizing c with
  | nil =>
    simp only [prefill, support_pure, Set.mem_singleton_iff] at ho
    subst out
    simp
  | cons k ks ih =>
    cases hc : c k with
    | some a =>
      simp only [prefill, hc] at ho
      intro j hj
      apply ih c ho
      cases hj with
      | inr h => exact Or.inr h
      | inl h =>
        rcases List.mem_cons.mp h with rfl | hj
        · exact Or.inr ⟨a,hc⟩
        · exact Or.inl hj
    | none =>
      simp only [prefill, hc] at ho
      obtain ⟨v, _, hv⟩ := (mem_support_bind_iff _ _ _).mp ho
      intro j hj
      apply ih (set c k v) hv
      by_cases he : j = k
      · subst j
        exact Or.inr ⟨v,by simp [set]⟩
      · simpa only [List.mem_cons, he, false_or, set, Function.update_of_ne he] using hj

/-- Resolve all reachable keys in advance, preserving the answers in the
starting cache. The program can then run against a fixed response function. -/
theorem fixedTableFrom (draw : K → ProbComp V) (P : OracleComp (Spec K V) O)
    (keys : List K) (fallback : V) (initial : Cache K V)
    (hq : IsQueryBoundP P (fun t => outside keys t = true) 0) :
    (prefill draw keys initial >>= fun c =>
      simulateQ (fixed (fun k => (c k).getD fallback)) P) =ᵈ run draw P initial := by
  refine (OracleComp.EvalDistEq.bind_congr_of_support _ (fun c hc => ?_)).trans
    (presample draw P keys initial)
  rw [runReady draw P keys c fallback (fun k hk => filled draw keys _ c hc k (Or.inl hk)) hq]

/-- The fixed response table for a run with an initially empty cache. -/
theorem fixedTable (draw : K → ProbComp V) (P : OracleComp (Spec K V) O)
    (keys : List K) (fallback : V)
    (hq : IsQueryBoundP P (fun t => outside keys t = true) 0) :
    (prefill draw keys (fun _ => none) >>= fun c =>
      simulateQ (fixed (fun k => (c k).getD fallback)) P) =ᵈ run draw P (fun _ => none) :=
  fixedTableFrom draw P keys fallback (fun _ => none) hq

/-- A terminating oracle schedule which receives only finitely many possible answers per
call has a finite set of reachable keys, even when the message space itself is infinite. -/
theorem finiteKeys [Fintype V] (P : OracleComp (Spec K V) O) :
    ∃ keys : List K, IsQueryBoundP P (fun t => outside keys t = true) 0 := by
  induction P using OracleComp.inductionOn with
  | pure o => exact ⟨[],isQueryBoundP_pure _ _ _⟩
  | query_bind t next ih =>
    classical
    choose children hchildren using ih
    let : Fintype ((Spec K V).Range t) := match t with
      | .inl n => inferInstanceAs (Fintype (Fin (n+1)))
      | .inr _ => inferInstanceAs (Fintype V)
    let here : List K := match t with | .inl _ => [] | .inr k => [k]
    let keys := here ++ Finset.univ.toList.flatMap children
    have sub (v) : children v ⊆ keys := by
      intro k hk
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, by simp, hk⟩)
    have ht : outside keys t = false := by
      have hh : here ⊆ keys := fun _ h => List.mem_append_left _ h
      cases t with
      | inl n => rfl
      | inr k => simpa [outside] using hh (show k ∈ [k] by simp)
    refine ⟨keys,(isQueryBoundP_query_bind_iff _ _ _ _).mpr ⟨Or.inl (by simp [ht]),?_⟩⟩
    intro v
    simp only [ht, Bool.false_eq_true, ite_false]
    apply IsQueryBoundP.of_imp _ (hchildren v)
    intro a ha
    cases a with
    | inl n => simp [outside] at ha
    | inr k => simpa [outside] using (fun hc => (of_decide_eq_true ha) (sub v hc))

end DeviceBinding.Signing.Table
