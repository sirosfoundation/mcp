-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.OrderedCompleteness
import Socket.Credential.PluginCache

/-! # One fixed-oracle contract supplies the ordered honest step

The local prover receives its preparation and the partial packet. A
uniform refusal bound holds for every fixed total oracle. Whenever a
reply is returned, the public fields are ready and its own verifier
accepts on that same function. The optional coverage condition concerns
the addresses already available after this local prover invocation.
-/

namespace Socket.Credential.Ordered
open OracleComp OracleSpec OracleObservation ENNReal VerifySchedule

variable {ι W F H R : Type} {A : ι → Type} [DecidableEq H] [SampleableType R]
    (V : Observer F A H R) (ready : F → Sigma A → Prop) (cached : Bool)
    (P : Prover W F A H R)

structure FixedRole (i : ι) (w : W) (x : Packet F A) (ε : ℝ≥0∞) : Prop where
  refusal (f : H → R) :
    Pr{let t ← simulateQ (fnImpl f) (P i w x)}[t = none] ≤ ε
  success (f : H → R) (a : A i) (ha : some a ∈ support (simulateQ (fnImpl f) (P i w x))) :
    ready x.1 ⟨i,a⟩ ∧
      ∀ b ∈ support (simulateQ (fnImpl f) (V.verify x.1 ⟨i,a⟩)), b = true
  coverage (need : cached) (σ τ : Cache H R) (a : A i)
      (ha : (some a,τ) ∈ support ((simulateQ roImpl (P i w x)).run σ)) :
    Covered τ (V.verify x.1 ⟨i,a⟩)

section Local
variable {V ready cached P} {i : ι} {w : W} {x : Packet F A} {ε : ℝ≥0∞}

/-- Every returned local reply satisfies the downstream condition at
its actual final table, even if the current table was populated. -/
theorem FixedRole.returned (h : FixedRole V ready cached P i w x ε)
    {σ τ : Cache H R} {a : A i}
    (ha : (some a,τ) ∈ support ((simulateQ roImpl (P i w x)).run σ)) :
    Valid V ready cached x.1 τ ⟨i,a⟩ := by
  let f := fun k => (τ k).getD (Classical.arbitrary R)
  have hf : Agrees f τ := by intro k r hr; simp [f,hr]
  have field := (h.success f a ((supported_fixed _ _ _ _ ha).2 f hf)).1
  have ok := fromProver (fun b => V.verify x.1 ⟨i,b⟩) (P i w x) σ
    (fun g _ b hb => (h.success g b hb).2) ha
  exact ⟨field,ok.2,fun need => h.coverage need σ τ a ha⟩

theorem FixedRole.failure [Fintype R] [Inhabited R]
    (h : FixedRole V ready cached P i w x ε) (σ : Cache H R) :
    Pr{let t ← (simulateQ roImpl (P i w x)).run σ}[¬ Delivered V ready cached i x.1 t] ≤ ε := by
  refine (prEvent_mono_of_support _ _ _ ?_).trans
    (lazy_bound (P i w x) σ (· = none) ε h.refusal)
  rintro ⟨_ | a,τ⟩ ht bad
  · rfl
  · exact False.elim (bad ⟨a,rfl,h.returned ht⟩)

end Local

/-- Eligibility of the actual input is the only link to the earlier
roles. The contract itself quantifies over local inputs alone. -/
theorem honest_fixed [Fintype R] [Inhabited R] (p : ProbComp (Private W F A H R))
    (past : List ι) (i : ι) (ε : ℝ≥0∞) (eligible : W → Packet F A → Prop)
    (atCall : ∀ x w σ, (some (x,w),σ) ∈ support (process P p past) →
      Good V ready cached past (some (x,w),σ) → eligible w x)
    (fixed : ∀ w x, eligible w x → FixedRole V ready cached P i w x ε) :
    Honest V ready cached P p past i ε := by
  intro x w σ hz good
  exact (fixed w x (atCall x w σ hz good)).failure σ

end Socket.Credential.Ordered
