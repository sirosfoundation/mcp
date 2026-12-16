-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.VerifierSchedule

/-! # Exact replay when all reachable calls are covered

At a logical read only the branch selected by the cached word needs
coverage. At a local coin draw every outcome must be covered. Addresses
can repeat across calls, within a component or across the whole list.
-/

namespace Socket.Credential.VerifySchedule
open OracleComp OracleSpec OracleObservation

variable {H R A Y Z : Type}

inductive Covered (σ : Cache H R) : Program H R Y → Prop
  | pure (y : Y) : Covered σ (Pure.pure y)
  | read (x : H) (r : R) (k : R → Program H R Y)
      (stored : σ x = some r) (tail : Covered σ (k r)) :
      Covered σ ((liftM ((unifSpec + (H →ₒ R)).query (.inr x)) : Program H R R) >>= k)
  | coin (n : ℕ) (k : Fin (n+1) → Program H R Y)
      (branches : ∀ i, Covered σ (k i)) :
      Covered σ ((liftM ((unifSpec + (H →ₒ R)).query (.inl n)) :
        Program H R (Fin (n+1))) >>= k)

theorem Covered.mono {σ τ : Cache H R} {p : Program H R Y}
    (h : Covered σ p) (e : Extends τ σ) : Covered τ p := by
  induction h with
  | pure y => exact .pure y
  | read x r k hx _ ih => exact .read x r k (e x r hx) ih
  | coin n k _ ih => exact .coin n k ih

theorem Covered.bind {σ : Cache H R} {p : Program H R Y} {k : Y → Program H R Z}
    (h : Covered σ p) (rest : ∀ y, Covered σ (k y)) : Covered σ (p >>= k) := by
  induction h with
  | pure y =>
    rw [pure_bind]
    exact rest y
  | read x r g hx _ ih =>
    rw [bind_assoc]
    exact .read x r _ hx ih
  | coin n g _ ih =>
    rw [bind_assoc]
    exact .coin n _ ih

variable (v : A → Program H R Bool) (xs : List A) (σ : Cache H R)

theorem covered (each : ∀ a ∈ xs, Covered σ (v a)) :
    Covered σ (verify v xs) := by
  induction xs with
  | nil => exact .pure true
  | cons a xs ih =>
    rw [verify]
    refine (each a List.mem_cons_self).bind fun _ => ?_
    exact (ih (fun x hx => each x (List.mem_cons_of_mem _ hx))).bind (fun _ => .pure _)

variable [DecidableEq H] [SampleableType R]

/-- This equality retains the entire coin program. No extra reads
are inserted into either computation. -/
theorem Covered.run {σ : Cache H R} {p : Program H R Y}
    (h : Covered σ p) (f : H → R) (hf : Agrees f σ) :
    (simulateQ roImpl p).run σ = (fun y => (y,σ)) <$> simulateQ (fnImpl f) p := by
  induction h with
  | pure y => simp
  | read x r k hx _ ih =>
    simp only [simulateQ_bind,simulateQ_spec_query,StateT.run_bind,roImpl,fnImpl,
      Derived.roStep_run_cached x σ hx,pure_bind,hf x r hx]
    exact ih
  | coin n k _ ih =>
    simp only [simulateQ_bind,simulateQ_spec_query,StateT.run_bind,roImpl,fnImpl,
      StateT.run_lift,bind_assoc,pure_bind,map_bind]
    exact bind_congr ih

theorem accepted_cached (ok : ∀ a ∈ xs, Pass σ (v a))
    (each : ∀ a ∈ xs, Covered σ (v a))
    {z : Bool × Cache H R} (hz : z ∈ support ((simulateQ roImpl (verify v xs)).run σ)) :
    z.1 = true ∧ z.2 = σ := by
  let f := fun k => (σ k).getD (Classical.arbitrary R)
  have hf : Agrees f σ := by intro k r h; simp [f,h]
  rw [(covered v xs σ each).run f hf,support_map] at hz
  obtain ⟨b,hb,rfl⟩ := hz
  exact ⟨pass v xs σ ok f hf b hb,rfl⟩

/-- Randomized verification with covered reads gives exactly the point
mass on the positive answer and the original table. -/
theorem replay (ok : ∀ a ∈ xs, Pass σ (v a)) (each : ∀ a ∈ xs, Covered σ (v a)) :
    (simulateQ roImpl (verify v xs)).run σ =ᵈ (pure (true,σ) : ProbComp _) := by
  let p := (simulateQ roImpl (verify v xs)).run σ
  have eq : p = (p >>= fun _ => pure (true,σ)) := by
    refine (bind_pure p).symm.trans ?_
    refine bind_congr_of_forall_mem_support p fun z hz => ?_
    obtain ⟨b,t⟩ := accepted_cached v xs σ ok each hz
    exact congrArg pure (Prod.ext b t)
  change p =ᵈ (pure (true,σ) : ProbComp _)
  rw [eq]
  exact EvalDistEq.bind_const p (pure (true,σ))

/-- When a fixed cache completion evaluates each component to a pure
successful result, replay is equality of programs as well. -/
theorem replay_eq (each : ∀ a ∈ xs, Covered σ (v a)) (f : H → R) (hf : Agrees f σ)
    (det : ∀ a ∈ xs, simulateQ (fnImpl f) (v a) = pure true) :
    (simulateQ roImpl (verify v xs)).run σ = pure (true,σ) := by
  rw [(covered v xs σ each).run f hf]
  suffices simulateQ (fnImpl f) (verify v xs) = pure true by rw [this,map_pure]
  clear each
  induction xs with
  | nil => simp [verify]
  | cons a xs ih =>
    simp only [verify,simulateQ_bind,simulateQ_pure,det a List.mem_cons_self,pure_bind,
      ih (fun x hx => det x (List.mem_cons_of_mem _ hx))]
    rfl

end Socket.Credential.VerifySchedule
