-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.OrderedWallet

/-! # One oracle program for the ordered honest process

The program receives only the optional partial packet and private state.
The lazy oracle handler alone holds the table. On a refusal subsequent
roles do not run, and the handler retains the attempted reads.
-/

namespace Socket.Credential.Ordered
open OracleComp OracleSpec OracleObservation

variable {ι W F H R : Type} {A : ι → Type} (P : Prover W F A H R)

def program : List ι → Option (Packet F A × W) → Program H R (Option (Packet F A × W))
  | [], z => pure z
  | _ :: _, none => pure none
  | i :: rest, some (x,w) => do
      let a ← P i w x
      program rest (a.map fun t => (push i x t,w))

theorem program_stops (roles : List ι) : program P roles none = pure none := by
  cases roles <;> rfl

theorem program_append (xs ys : List ι) (z : Option (Packet F A × W)) :
    program P (xs ++ ys) z = (program P xs z >>= program P ys) := by
  induction xs generalizing z with
  | nil => simp [program]
  | cons i xs ih =>
    rcases z with _ | ⟨x,w⟩
    · simp only [program_stops,pure_bind]
    · simp only [List.cons_append,program,bind_assoc,ih]

/-- Sum a separate allowance for every occurrence in the list. This
bound excludes any work performed to generate the initial state. -/
theorem program_calls (roles : List ι) (which : ℕ ⊕ H → Prop) [DecidablePred which]
    (cost : ι → ℕ)
    (limited : ∀ i ∈ roles, ∀ w x, IsQueryBoundP (P i w x) which (cost i))
    (z : Option (Packet F A × W)) :
    IsQueryBoundP (program P roles z) which (roles.map cost).sum := by
  induction roles generalizing z with
  | nil => exact isQueryBoundP_pure _ _ 0
  | cons i rest ih =>
    rcases z with _ | ⟨x,w⟩
    · rw [program_stops]
      exact isQueryBoundP_pure _ _ _
    · rw [program,List.map_cons,List.sum_cons]
      refine isQueryBoundP_bind (limited i List.mem_cons_self w x) (fun _ _ => ?_)
      exact ih (fun j hj => limited j (List.mem_cons_of_mem _ hj)) _

/-- A successful reply retains the original preparation, front and
order of the roles. Repeated occurrences remain individually visible. -/
theorem program_order (roles : List ι) (x : Packet F A) (w : W)
    {y : Packet F A} {u : W} (hz : some (y,u) ∈ support (program P roles (some (x,w)))) :
    u = w ∧ y.1 = x.1 ∧ y.2.map Sigma.fst = x.2.map Sigma.fst ++ roles := by
  induction roles generalizing x with
  | nil =>
    simp only [program,support_pure,Set.mem_singleton_iff,Option.some.injEq,Prod.mk.injEq] at hz
    obtain ⟨rfl,rfl⟩ := hz
    simp
  | cons i rest ih =>
    rw [program,mem_support_bind_iff] at hz
    obtain ⟨_ | a,_,h⟩ := hz
    · simp [program_stops] at h
    · obtain ⟨hw,hf,order⟩ := ih (push i x a) h
      exact ⟨hw,hf,by simpa [push] using order⟩

variable [DecidableEq H] [SampleableType R]

/-- Equality of the actual computations includes the final table on
every branch, even when the last executed role fails. -/
theorem program_law (start : ProbComp (Private W F A H R)) (roles : List ι) :
    process P start roles = (start >>= fun z =>
      (simulateQ roImpl (program P roles z.1)).run z.2) := by
  induction roles generalizing start with
  | nil => simp [process,program]
  | cons i rest ih =>
    change process P (start >>= realStep P i) rest = _
    rw [ih,bind_assoc]
    apply bind_congr
    rintro ⟨_ | ⟨x,w⟩,σ⟩
    · simp only [realStep,program_stops,pure_bind,simulateQ_pure,StateT.run_pure]
    · simp only [realStep,bind_map_left,program,simulateQ_bind,StateT.run_bind]
      apply bind_congr
      rintro ⟨_ | a,τ⟩ <;> rfl

/-- The observer sees the same optional packet and the same two tables.
Only the prover roles are counted by `program_calls`. -/
theorem real_law (V : Observer F A H R) (start : ProbComp (Private W F A H R))
    (roles : List ι) :
    real V P start roles = (do
      let z ← start
      let t ← (simulateQ roImpl (program P roles z.1)).run z.2
      finish V (expose t)) := by
  simp only [real,program_law,bind_map_left,bind_assoc]

end Socket.Credential.Ordered
