-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.HeldReport
import Socket.Proofs.S3.Step

/-! One shared trace for a separately enrolled holder, including refusals and observer reads. -/

namespace Socket.Credential.Exposure
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal MeasureTheory
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {H V N O S : Type}
abbrev Output (H V O : Type) := (Option O × Cache H V) × Option Bool
abbrev Call (H V N O : Type) :=
  Session.Kernel (Option N) (Cache H V) (Option (Output H V O))
abbrev Trace (S H V N O : Type) :=
  Session.History S (Cache H V) (Option N) (Option (Output H V O))

/-- The observer sees its own replies, the released packet or refusal,
and the decision. Cache snapshots are confined to the scored trace. -/
structure Round (S H V N O : Type) where
  ask : S → OracleObservation.Program H V (Option N × S)
  queries : ℕ
  bound : ∀ s, IsQueryBoundP (ask s) (· matches .inr _) queries
  observe : S → Option N → Option (Option O × Option Bool) → S

abbrev Plan (S H V N O : Type) := List (Round S H V N O)

def Round.install (a : Round S H V N O) :
    Session.Round S H V (Option N) (Option (Output H V O)) where
  ask s _ := a.ask s
  queries := a.queries
  bound s _ := a.bound s
  observe s i z := a.observe s i (z.1.map fun y => (y.1.1,y.2))

abbrev Result (H V O : Type) := (Option O × Cache H V) × Option Bool × Cache H V
def serve (f : N → Cache H V → ProbComp (Result H V O)) : Call H V N O
  | none, t => pure (none,t)
  | some i, t => (fun z => (some (z.1,z.2.1),z.2.2)) <$> f i t

def reads (a : Plan S H V N O) : ℕ := (a.map Round.queries).sum

def Fresh {B : Type} (bare : O → B) (nonce : N) (submitted : B)
    (h : Trace S H V N O) : Prop :=
  ∀ row ∈ h.1, ∀ i, row.1.1 = some i →
    nonce ≠ i ∧ ∀ y, row.2.1 = some y → ∀ o, y.1.1 = some o → submitted ≠ bare o

def Growth (call : Call H V N O) (g : ℕ) :=
  ∀ i t n, CacheSize t n → ∀ z ∈ support (call i t), CacheSize z.2 (n+g)

theorem grow (f : N → Cache H V → ProbComp (Result H V O)) (g : ℕ)
    (step : ∀ i t n, CacheSize t n → ∀ z ∈ support (f i t), CacheSize z.2.2 (n+g)) :
    Growth (serve f) g := by
  rintro (_|i) t n h z hz
  · simp only [serve,support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact h.mono (Nat.le_add_right _ _)
  · rw [serve,support_map] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    exact step i t n h y hy

variable [DecidableEq H] [SampleableType V]

noncomputable def play (call : Call H V N O) (a : Plan S H V N O) (s : S) (t : Cache H V) :
    ProbComp (Trace S H V N O) :=
  Session.run call ((a.map Round.install).map Session.Round.step) s t

theorem size (call : Call H V N O) (g : ℕ) (growth : Growth call g)
    (a : Plan S H V N O) (s : S) (t : Cache H V) (n : ℕ) (h : CacheSize t n)
    {z} (hz : z ∈ support (play call a s t)) :
    CacheSize z.2.2 (n + reads a + g*a.length) := by
  induction a generalizing n s t z with
  | nil =>
    simp only [play,List.map_nil,Session.run,support_pure,Set.mem_singleton_iff] at hz
    subst z
    simpa [reads] using h
  | cons a rest ih =>
    simp only [play,List.map_cons,Session.run,mem_support_bind_iff,support_pure,
      Set.mem_singleton_iff] at hz
    obtain ⟨q,hq,y,hy,tail,ht,rfl⟩ := hz
    have hs := (Session.observer_effect a.install s t hq).2 n h
    have now := growth _ _ _ hs _ hy
    have last := ih _ _ _ now ht
    dsimp only
    rw [show reads (a :: rest) = a.queries + reads rest by simp [reads],List.length_cons,
      Nat.mul_succ]
    exact last.mono (by change n + a.queries + g + reads rest + g * rest.length ≤ _; omega)

noncomputable def charge (loss : ℕ → ℝ≥0∞) (g : ℕ) (a : Plan S H V N O) (n : ℕ) :=
  Session.schedule loss g (a.map Round.install) n

theorem adaptive (real sim : Call H V N O) (loss : ℕ → ℝ≥0∞) (g : ℕ)
    (step : ∀ i t n, CacheSize t n → Session.tv (real i t) (sim i t) ≤ loss n)
    (growth : Growth real g)
    (a : Plan S H V N O) (s : S) (t : Cache H V) (n : ℕ) (h : CacheSize t n) :
    Session.tv (play real a s t) (play sim a s t) ≤ charge loss g a n := by
  let : MeasurableSpace (Trace S H V N O) := ⊤
  refine (measureETVDist_comm _ _).trans_le
    (Session.oracle_bound sim real (fun _ => True) loss g ?_ (fun i _ => growth i)
      (a.map Round.install) s t n h ?_)
  · intro i _ u m hu
    let : MeasurableSpace (Option (Output H V O) × Cache H V) := ⊤
    exact (measureETVDist_comm _ _).trans_le (step i u m hu)
  · clear h
    induction a generalizing s t with
    | nil => trivial
    | cons a rest ih =>
      exact fun _ _ => ⟨trivial,fun _ _ => ih _ _⟩

end Socket.Credential.Exposure
