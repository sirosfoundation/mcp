-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.OrderedCompleteness
import Socket.Credential.LocalCacheCover

/-! # Acceptance and simulation on the same recorded program

Real and simulated executions both retain the optional packet, the cache
at the end of the wallet, the optional decision and the post-verifier cache.
No freshness, success or validity test filters either distribution.
-/

namespace Socket.Credential.Ordered
open OracleComp OracleSpec OracleObservation ENNReal

variable {ι W F H R : Type} {A : ι → Type}

def Preserves (S : Model F A H R) : Prop :=
  ∀ i x σ, ∀ t ∈ support (S i x σ), Extends t.2 σ

abbrev Fresh (F : Type) (A : ι → Type) (H R : Type) :=
  (i : ι) → Packet F A → ProbComp (Option (A i) × Cache H R)

def install (S : Fresh F A H R) : Model F A H R :=
  fun i x σ => LocalCache.attach σ <$> S i x

theorem install_preserves (S : Fresh F A H R) : Preserves (install S) :=
  fun _ _ _ _ h => LocalCache.attached _ _ h

def Retained (σ : Cache H R) (y : Report F A H R) : Prop :=
  Extends y.1.2 σ ∧ Extends y.2.2 y.1.2 ∧
  (y.1.1 = none → y.2.1 = none ∧ y.2.2 = y.1.2)

variable [DecidableEq H] [SampleableType R]
    (V : Observer F A H R) (P : Prover W F A H R) (S : Model F A H R)
    (p : ProbComp (Private W F A H R)) (q : ProbComp (Shown F A H R))

theorem after (σ : Cache H R) (z : Shown F A H R) (old : Extends z.2 σ)
    (y : Report F A H R) (hy : y ∈ support (finish V z)) : Retained σ y := by
  rcases z with ⟨_ | x,τ⟩
  · simp only [finish,support_pure,Set.mem_singleton_iff] at hy
    subst y
    exact ⟨old,fun _ _ h => h,fun _ => ⟨rfl,rfl⟩⟩
  · simp only [finish] at hy
    split at hy
    · rw [support_map] at hy
      obtain ⟨t,run,rfl⟩ := hy
      exact ⟨old,LocalCache.real_extends _ _ (z := t) run,fun h => by cases h⟩
    · rw [support_pure,Set.mem_singleton_iff] at hy
      subst y
      exact ⟨old,fun _ _ h => h,fun _ => ⟨rfl,rfl⟩⟩

theorem real_retains (σ : Cache H R) (init : ∀ z ∈ support p, Extends z.2 σ)
    (order : List ι) (y : Report F A H R) (hy : y ∈ support (real V P p order)) :
    Retained σ y := by
  rw [real,bind_map_left,mem_support_bind_iff] at hy
  obtain ⟨z,hz,run⟩ := hy
  refine after V σ _ ?_ y run
  change Extends z.2 σ
  clear run
  induction order using List.reverseRecOn generalizing z with
  | nil => exact init z hz
  | append_singleton past i ih =>
    rw [process_next,mem_support_bind_iff] at hz
    obtain ⟨⟨_ | ⟨x,w⟩,τ⟩,h,g⟩ := hz
    · simp only [realStep,support_pure,Set.mem_singleton_iff] at g
      subst z
      exact ih _ h
    · simp only [realStep,support_map] at g
      obtain ⟨t,ht,rfl⟩ := g
      exact fun a r e => LocalCache.real_extends _ _ (z := t) ht a r (ih _ h a r e)

theorem ideal_retains (σ : Cache H R) (init : ∀ z ∈ support q, Extends z.2 σ)
    (keep : Preserves S) (order : List ι) (y : Report F A H R)
    (hy : y ∈ support (ideal V S q order)) : Retained σ y := by
  rw [ideal,mem_support_bind_iff] at hy
  obtain ⟨z,hz,run⟩ := hy
  refine after V σ z ?_ y run
  clear run
  induction order using List.reverseRecOn generalizing z with
  | nil => exact init z hz
  | append_singleton past i ih =>
    rw [visible_next,mem_support_bind_iff] at hz
    obtain ⟨⟨_ | x,τ⟩,h,g⟩ := hz
    · simp only [fakeStep,support_pure,Set.mem_singleton_iff] at g
      subst z
      exact ih _ h
    · simp only [fakeStep,support_map] at g
      obtain ⟨t,ht,rfl⟩ := g
      exact fun a r e => keep i x τ t ht a r (ih _ h a r e)

variable (order : List ι) (ready : F → Sigma A → Prop) (cached : Bool) (ε δ : ι → ℝ≥0∞)

/-- The observer is the same public continuation in both bounds. -/
theorem joint
    (honest : ∀ past i, Next order past i → Honest V ready cached P p past i (ε i))
    (gate : Releases V ready order)
    (law : ∀ past i, Next order past i →
      Local P S (process P p past) (visible S q past) i (fun _ _ => δ i)) :
    Pr{let y ← real V P p order}[¬ Success cached y] ≤
      Pr{let z ← p}[¬ Good V ready cached [] z] + (order.map ε).sum ∧
    Session.tv (real V P p order) (ideal V S q order) ≤
      Session.tv (expose <$> p) q + (order.map δ).sum :=
  ⟨completeness V ready cached P p order ε honest gate,
    privacy_uniform P S p q δ V order law⟩

/-- Each fresh transcript includes its own entire table, including on
failure. Charge touching the old domain once for that role. -/
theorem joint_fresh (M : Fresh F A H R) (η : ι → ℝ≥0∞)
    (honest : ∀ past i, Next order past i → Honest V ready cached P p past i (ε i))
    (gate : Releases V ready order)
    (law : ∀ past i, Next order past i → ∀ x w σ,
      (some (x,w),σ) ∈ support (process P p past) →
      (some x,σ) ∈ support (visible (install M) q past) →
      Session.tv (LocalCache.fresh (P i w x)) (M i x) ≤ δ i ∧
      LocalCache.charge (P i w x) σ ≤ η i) :
    Pr{let y ← real V P p order}[¬ Success cached y] ≤
      Pr{let z ← p}[¬ Good V ready cached [] z] + (order.map ε).sum ∧
    Session.tv (real V P p order) (ideal V (install M) q order) ≤
      Session.tv (expose <$> p) q + (order.map (fun i => δ i + η i)).sum := by
  apply joint V P (install M) p q order ready cached ε (fun i => δ i + η i) honest gate
  intro past i e x w σ hw hp
  obtain ⟨h,c⟩ := law past i e x w σ hw hp
  exact (LocalCache.simulate _ _ _ h).trans (add_le_add le_rfl c)

end Socket.Credential.Ordered
