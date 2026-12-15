-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.AdaptiveSession
import Socket.Proofs.S3.Cache
import Socket.Proofs.Priv.OracleReadback

/-! # Interleaved observations of the actual lazy oracle

The observer sees the incoming table, then runs a bounded adaptive
client with coins and reads on that same table. Step budgets count
logical oracle calls. Table sizes count populated cells. -/

namespace Socket.Credential.Session

open OracleComp OracleSpec ENNReal

variable {S H V R Y : Type}

structure Round (S H V R Y : Type) where
  ask : S → Cache H V → OracleObservation.Program H V (R × S)
  queries : ℕ
  bound : ∀ s table, IsQueryBoundP (ask s table) (· matches .inr _) queries
  observe : S → R → (Y × Cache H V) → S

variable [DecidableEq H] [SampleableType V]

noncomputable def Round.step (a : Round S H V R Y) : Step S (Cache H V) R Y where
  ask s t := (fun z => (z.1.1,z.1.2,z.2)) <$> (simulateQ roImpl (a.ask s t)).run t
  observe := a.observe

theorem observer_effect (a : Round S H V R Y) (s : S) (t : Cache H V)
    {z} (hz : z ∈ support (a.step.ask s t)) :
    OracleObservation.Extends z.2.2 t ∧
    ∀ n, CacheSize t n → CacheSize z.2.2 (n + a.queries) := by
  simp only [Round.step,support_map] at hz
  obtain ⟨⟨b,u⟩,hb,rfl⟩ := hz
  exact ⟨(OracleObservation.supported_fixed (a.ask s t) t u b hb).1,
    fun n hn => roImpl_size (a.ask s t) _ n t (a.bound s t) hn _ hb⟩

theorem consistent (call : Kernel R (Cache H V) Y)
    (preserves : ∀ r t, ∀ z ∈ support (call r t), OracleObservation.Extends z.2 t)
    (rounds : List (Round S H V R Y)) (s : S) (t : Cache H V)
    {z} (hz : z ∈ support (run call (rounds.map Round.step) s t)) :
    Follows (fun a b => OracleObservation.Extends b a) t z.1 z.2.2 := by
  refine follows call (fun a b => OracleObservation.Extends b a) preserves _ s t ?_ hz
  intro step hstep s u q hq
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hstep
  exact (observer_effect a s u hq).1

/-- At each round, charge the maximum prior size after the observer's
own queries. Add the call's growth allowance only for later rounds. -/
noncomputable def schedule (loss : ℕ → ℝ≥0∞) (growth : ℕ) :
    List (Round S H V R Y) → ℕ → ℝ≥0∞
  | [], _ => 0
  | a :: rest, n => loss (n + a.queries) + schedule loss growth rest (n + a.queries + growth)

theorem oracle_bound (left right : Kernel R (Cache H V) Y) (eligible : R → Prop)
    (loss : ℕ → ℝ≥0∞) (growth : ℕ)
    (one : ∀ r, eligible r → ∀ t n, CacheSize t n → tv (left r t) (right r t) ≤ loss n)
    (next : ∀ r, eligible r → ∀ t n, CacheSize t n →
      ∀ z ∈ support (right r t), CacheSize z.2 (n+growth))
    (rounds : List (Round S H V R Y)) (s : S) (t : Cache H V) (n : ℕ) (size : CacheSize t n)
    (path : OnPath right (fun r _ => eligible r) (rounds.map Round.step) s t) :
    tv (run left (rounds.map Round.step) s t) (run right (rounds.map Round.step) s t) ≤
      schedule loss growth rounds n := by
  let permit : R → Cache H V → ℝ≥0∞ → Prop := fun r u ε =>
    eligible r ∧ ∃ k, CacheSize u k ∧ ε = loss k
  refine bounded left right permit ?_ _ s t _ ?_
  · rintro r u _ ⟨ok,k,hk,rfl⟩
    exact one r ok u k hk
  induction rounds generalizing s t n with
  | nil => trivial
  | cons a rest ih =>
    simp only [List.map_cons,Budget,schedule]
    intro q hq
    have hs := (observer_effect a s t hq).2 n size
    obtain ⟨ok,later⟩ := path q hq
    exact ⟨_,_,⟨ok,_,hs,rfl⟩,le_rfl,fun z hz =>
      ih _ _ _ (next q.1 ok _ _ hs z hz) (later z hz)⟩


omit [DecidableEq H] [SampleableType V] in
/-- k rounds, at most q observer calls per round, and at most g new
cells per presentation. The fixed term is paid once per presentation.
An earlier presentation contributes to each strictly later round. -/
theorem affine_schedule (fixed rate : ℝ≥0∞) (g : ℕ) (rounds : List (Round S H V R Y))
    (n q : ℕ) (cap : ∀ a ∈ rounds, a.queries ≤ q) :
    schedule (fun k => fixed + (k : ℝ≥0∞) * rate) g rounds n ≤
      rounds.length * fixed +
      ((rounds.length * (n+q) + (g+q) * rounds.length.choose 2 : ℕ) : ℝ≥0∞) * rate := by
  induction rounds generalizing n with
  | nil => simp [schedule]
  | cons a rest ih =>
    rw [schedule,List.length_cons]
    have c := cap a (List.mem_cons_self ..)
    have h := ih (n + a.queries + g) (fun b hb => cap b (List.mem_cons_of_mem _ hb))
    refine (add_le_add le_rfl h).trans ?_

    calc
      _ ≤ fixed + ((n+q : ℕ) : ℝ≥0∞) * rate +
          (rest.length * fixed +
            ((rest.length * (n + q + g + q) + (g+q) * rest.length.choose 2 : ℕ) : ℝ≥0∞) * rate) := by
              gcongr
      _ = _ := by
        rw [Nat.choose_succ_succ,Nat.choose_one_right]
        push_cast
        ring

end Socket.Credential.Session
