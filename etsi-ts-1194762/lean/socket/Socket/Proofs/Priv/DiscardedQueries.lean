-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.Attempt
import Socket.Proofs.Derived.Proj

/-! # Unobserved queries to an ordinary classical random oracle

A hidden computation can read more cells on an abort than a short-circuiting
holder. If its result is discarded, all subsequent ordinary random-oracle
observations have exactly the same distribution. This equivalence concerns
the public output of the continuation; directly inspecting the internal
set of cached addresses would distinguish some executions.
-/
namespace Socket.OracleObservation
open OracleComp OracleSpec
variable {H F A B : Type} [DecidableEq H] [SampleableType F]
abbrev Program (H F : Type) := OracleComp (unifSpec + (H →ₒ F))
def output (p : Program H F A) (c : Cache H F) : ProbComp A := Prod.fst <$> (simulateQ roImpl p).run c

private theorem coin (n : Nat) (k : Fin (n+1) → Program H F A) (c : Cache H F) :
    output ((liftM ((unifSpec + (H →ₒ F)).query (.inl n)) : Program H F (Fin (n+1))) >>= k) c =
      (liftM (unifSpec.query n) : ProbComp _) >>= fun a => output (k a) c := by
  simp [output, roImpl, StateT.run_bind, StateT.run_lift, map_bind]

private theorem hit (x : H) (k : F → Program H F A) (c : Cache H F) {v : F} (h : c x = some v) :
    output ((liftM ((unifSpec + (H →ₒ F)).query (.inr x)) : Program H F F) >>= k) c = output (k v) c := by
  simp only [output, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, roImpl,
    Derived.roStep_run_cached _ _ h, pure_bind]

private theorem miss (x : H) (k : F → Program H F A) (c : Cache H F) (h : c x = none) :
    output ((liftM ((unifSpec + (H →ₒ F)).query (.inr x)) : Program H F F) >>= k) c =
      ($ᵗ F) >>= fun v => output (k v) (Function.update c x (some v)) := by
  simp only [output, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, roImpl,
    roStep_run_fresh _ _ h, map_bind, bind_map_left]

private theorem presample (p : Program H F A) (x : H) (c : Cache H F) (h : c x = none) :
    (($ᵗ F) >>= fun v => output p (Function.update c x (some v))) =ᵈ output p c := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure a =>
    simp only [output, simulateQ_pure, StateT.run_pure, map_pure]
    exact EvalDistEq.bind_const _ _
  | query_bind t next ih =>
    cases t with
    | inl n =>
      change (($ᵗ F) >>= fun v => output ((liftM ((unifSpec + (H →ₒ F)).query (.inl n)) : Program H F (Fin (n+1))) >>= next) (Function.update c x (some v))) =ᵈ output ((liftM ((unifSpec + (H →ₒ F)).query (.inl n)) : Program H F (Fin (n+1))) >>= next) c
      rw [coin]
      simp_rw [coin]
      exact (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun v => ih v c h)
    | inr y =>
      by_cases hy : y = x
      · subst y
        rw [miss _ _ _ h]
        exact EvalDistEq.bind_right _ fun v => by rw [hit x next _ (Function.update_self ..)]
      · cases hc : c y with
        | some a =>
          have hu (v : F) : Function.update c x (some v) y = some a := by simp [hy, hc]
          simp only [hit _ _ _ hc, hit _ _ _ (hu _)]
          exact ih a c h
        | none =>
          have hu (v : F) : Function.update c x (some v) y = none := by simp [hy, hc]
          simp only [miss _ _ _ hc, miss _ _ _ (hu _)]
          refine (EvalDistEq.bind_bind_swap _ _ _).trans (EvalDistEq.bind_right _ fun v => ?_)
          simpa only [Function.update_comm (Ne.symm hy)] using
            ih v (Function.update c y (some v)) (by simp [(Ne.symm hy), h])

/-- An arbitrary terminating sequence of hidden, ordinary oracle and coin
queries can be dropped when none of its returned data reaches the observer. -/
theorem discard (p : Program H F A) (observer : Program H F B) (c : Cache H F) :
    output (p >>= fun _ => observer) c =ᵈ output observer c := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure a => simp
  | query_bind t next ih =>
    rw [bind_assoc]
    cases t with
    | inl n =>
      rw [coin]
      exact (EvalDistEq.bind_right _ fun v => ih v c).trans (EvalDistEq.bind_const _ _)
    | inr x =>
      cases hc : c x with
      | some v => rw [hit _ _ _ hc]; exact ih v c
      | none =>
        rw [miss _ _ _ hc]
        exact (EvalDistEq.bind_right _ fun v => ih v _).trans (presample observer x c hc)

/-- Equivalence for arbitrary public continuations from an arbitrary previous
cache. It composes across adaptive use of different holder implementations. -/
def Equivalent (p q : Program H F A) : Prop :=
  ∀ (k : A → Program H F Bool) (c : Cache H F), output (p >>= k) c =ᵈ output (q >>= k) c

theorem bind {p q : Program H F A} {left right : A → Program H F B} (hp : Equivalent p q)
    (ht : ∀ a, Equivalent (left a) (right a)) : Equivalent (p >>= left) (q >>= right) := by
  intro k c
  simp only [bind_assoc]
  refine (hp (fun a => left a >>= k) c).trans ?_
  simp only [output, simulateQ_bind, StateT.run_bind, map_bind]
  apply EvalDistEq.bind_right
  intro z
  simpa only [output, simulateQ_bind, StateT.run_bind, map_bind] using ht z.1 k z.2

theorem simulate {ι : Type} {S : OracleSpec ι} (left right : QueryImpl S (Program H F))
    (h : ∀ t, Equivalent (left t) (right t)) (p : OracleComp S A) :
    Equivalent (simulateQ left p) (simulateQ right p) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro k c; simp
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    exact bind (h t) ih

end Socket.OracleObservation
