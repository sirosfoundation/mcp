-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.OracleReadback

/-! # Ordered verification on one actual lazy table

Every component has its own arbitrary terminating verifier. Its later
queries may depend on previous replies and its own coins. The joint
verifier runs every occurrence in list order, retaining the final table.
The local correctness premise only concerns fixed oracles consistent
with the table after the component was produced.
-/

namespace Socket.Credential.VerifySchedule
open OracleComp OracleSpec OracleObservation

variable {H R A : Type}

def Pass (σ : Cache H R) (p : Program H R Bool) : Prop :=
  ∀ f : H → R, Agrees f σ → ∀ b ∈ support (simulateQ (fnImpl f) p), b = true

theorem Pass.mono {σ τ : Cache H R} {p : Program H R Bool}
    (h : Pass σ p) (e : Extends τ σ) : Pass τ p :=
  fun f hf => h f (fun k a ha => hf k a (e k a ha))

variable (v : A → Program H R Bool)

def verify : List A → Program H R Bool
  | [] => pure true
  | a :: xs => do
      let head ← v a
      let tail ← verify xs
      pure (head && tail)

theorem append (xs ys : List A) :
    verify v (xs ++ ys) = (do
      let left ← verify v xs
      let right ← verify v ys
      pure (left && right)) := by
  induction xs with
  | nil => simp only [List.nil_append,verify,pure_bind,Bool.true_and,bind_pure]
  | cons a xs ih => simp only [List.cons_append,verify,ih,bind_assoc,pure_bind,Bool.and_assoc]

/-- Every repeated entry and every repeated read costs another call.
The predicate can count just oracle queries or include the coin queries. -/
theorem calls (xs : List A) (which : ℕ ⊕ H → Prop) [DecidablePred which] (cost : A → ℕ)
    (limited : ∀ a ∈ xs, IsQueryBoundP (v a) which (cost a)) :
    IsQueryBoundP (verify v xs) which (xs.map cost).sum := by
  induction xs with
  | nil => exact isQueryBoundP_pure _ _ 0
  | cons a xs ih =>
    rw [verify,List.map_cons,List.sum_cons]
    refine isQueryBoundP_bind (limited a List.mem_cons_self) (fun _ _ => ?_)
    refine isQueryBoundP_bind (m := 0)
      (ih (fun x hx => limited x (List.mem_cons_of_mem _ hx))) (fun _ _ => ?_)
    exact isQueryBoundP_pure _ _ 0

theorem pass (xs : List A) (σ : Cache H R) (ok : ∀ a ∈ xs, Pass σ (v a)) :
    Pass σ (verify v xs) := by
  induction xs with
  | nil =>
    intro f _ b h
    simpa only [verify,simulateQ_pure,support_pure,Set.mem_singleton_iff] using h
  | cons a xs ih =>
    intro f hf b h
    simp only [verify,simulateQ_bind,simulateQ_pure,mem_support_bind_iff,
      support_pure,Set.mem_singleton_iff] at h
    obtain ⟨b₀,h₀,b₁,h₁,rfl⟩ := h
    rw [ok a List.mem_cons_self f hf _ h₀,
      ih (fun x hx => ok x (List.mem_cons_of_mem _ hx)) f hf _ h₁]
    rfl

variable [DecidableEq H] [SampleableType R]

/-- A fixed-oracle prover guarantee supplies the local predicate at
the table of the actual returned component. No private coins are reused
by the verifier. -/
theorem fromProver (p : Program H R (Option A)) (σ : Cache H R)
    (correct : ∀ f : H → R, Agrees f σ → ∀ a, some a ∈ support (simulateQ (fnImpl f) p) →
      ∀ b ∈ support (simulateQ (fnImpl f) (v a)), b = true)
    {a : A} {τ : Cache H R}
    (hz : (some a,τ) ∈ support ((simulateQ roImpl p).run σ)) :
    Extends τ σ ∧ Pass τ (v a) := by
  obtain ⟨keep,run⟩ := supported_fixed _ _ _ _ hz
  exact ⟨keep,fun f hf => correct f (fun k r h => hf k r (keep k r h)) a (run f hf)⟩

theorem Pass.run {σ : Cache H R} {p : Program H R Bool}
    (ok : Pass σ p) {z : Bool × Cache H R}
    (hz : z ∈ support ((simulateQ roImpl p).run σ)) :
    z.1 = true ∧ Extends z.2 σ := by
  obtain ⟨keep,run⟩ := supported_fixed p σ z.2 z.1 hz
  let f := fun k => (z.2 k).getD (Classical.arbitrary R)
  have hf : Agrees f z.2 := by intro k r h; simp [f,h]
  exact ⟨ok f (fun k r h => hf k r (keep k r h)) _ (run f hf),keep⟩

/-- Fresh reads count here. Acceptance alone does not force the final
table to equal the initial table. -/
theorem accepted (xs : List A) (σ : Cache H R) (ok : ∀ a ∈ xs, Pass σ (v a))
    {z : Bool × Cache H R} (hz : z ∈ support ((simulateQ roImpl (verify v xs)).run σ)) :
    z.1 = true ∧ Extends z.2 σ :=
  (pass v xs σ ok).run hz

end Socket.Credential.VerifySchedule
