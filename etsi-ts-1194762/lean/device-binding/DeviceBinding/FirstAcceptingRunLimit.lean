-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9FirstAcceptingCenter

/-! # A prefix limit on black-box prover calls

The program transformation keeps coins and stops before the next
over-budget query. The bound is on complete reruns, not time. -/

open OracleComp OracleSpec Rewinding
namespace Socket.FirstAccepting
namespace RunLimit

variable {Q A B : Type}

/-- Refuse the next costly call when the budget reaches zero. -/
def stop : ℕ → B → OracleComp (unifSpec + rerunSpec Q A) B →
    OracleComp (unifSpec + rerunSpec Q A) B
  | _, _, .pure x => pure x
  | n, fallback, .queryBind (.inl t) k =>
      .queryBind (.inl t) fun a => stop n fallback (k a)
  | 0, fallback, .queryBind (.inr _) _ => pure fallback
  | n+1, fallback, .queryBind (.inr t) k =>
      .queryBind (.inr t) fun a => stop n fallback (k a)

theorem budget (P : OracleComp (unifSpec + rerunSpec Q A) B) (fallback : B) (n : ℕ) :
    IsQueryBoundP (stop n fallback P) (fun q => q.isRight = true) n := by
  induction P using OracleComp.inductionOn generalizing n with
  | pure x => change IsQueryBoundP (pure x : OracleComp _ _) _ _; simp
  | query_bind t k ih =>
    cases t with
    | inl t =>
      change IsQueryBoundP (liftM ((unifSpec + rerunSpec Q A).query (.inl t)) >>=
        fun u => stop n fallback (k u)) _ _
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl (by simp), fun u => by simpa using ih u n⟩
    | inr t =>
      cases n with
      | zero => change IsQueryBoundP (pure fallback : OracleComp _ _) _ _; simp
      | succ n =>
        change IsQueryBoundP (liftM ((unifSpec + rerunSpec Q A).query (.inr t)) >>=
          fun u => stop n fallback (k u)) _ _
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inr (by omega), fun u => by simpa using ih u n⟩

variable {ι σ : Type} {spec : OracleSpec ι} {init : ProbComp σ}
    {impl : QueryImpl spec (StateT σ ProbComp)}
    (D : ResetPolicy init impl) (run : Q → OracleComp spec A)

def execute (P : OracleComp (unifSpec + rerunSpec Q A) B) (w : D.World) (j : ℕ) :
    ProbComp (B × ℕ) :=
  (fun z => (z.1,z.2.2)) <$> (simulateQ (coins (S := D.World × ℕ) + D.rerun run) P).run (w,j)

theorem execute_free (t : ℕ) (k : (unifSpec.Range t) → OracleComp (unifSpec + rerunSpec Q A) B)
    (w : D.World) (j : ℕ) :
    execute D run (liftM ((unifSpec + rerunSpec Q A).query (.inl t)) >>= k) w j =
      ((liftM (unifSpec.query t)) : ProbComp _) >>= fun u => execute D run (k u) w j := by
  simp only [execute, simulateQ_bind, StateT.run_bind, simulateQ_spec_query, map_bind]
  rfl

theorem execute_call (t : Q) (k : A → OracleComp (unifSpec + rerunSpec Q A) B)
    (w : D.World) (j : ℕ) :
    execute D run (liftM ((unifSpec + rerunSpec Q A).query (.inr t)) >>= k) w j =
      ((simulateQ D.answer (run t)).run (w,D.begin)) >>=
        fun z => execute D run (k z.1) z.2.1 (j+1) := by
  simp only [execute, simulateQ_bind, StateT.run_bind, simulateQ_spec_query, map_bind]
  change ((fun z => (z.1, (z.2.1, j + 1))) <$>
    (simulateQ D.answer (run t)).run (w,D.begin)) >>= _ = _
  erw [bind_map_left]


theorem grows (P : OracleComp (unifSpec + rerunSpec Q A) B) (w : D.World) (j : ℕ)
    (z) (hz : z ∈ support (execute D run P w j)) : j ≤ z.2 := by
  induction P using OracleComp.inductionOn generalizing w j with
  | pure b =>
    simp [execute] at hz
    subst z; exact le_rfl
  | query_bind t k ih =>
    cases t with
    | inl t =>
      rw [execute_free,mem_support_bind_iff] at hz
      obtain ⟨u,_,h⟩ := hz
      exact ih u w j h
    | inr t =>
      rw [execute_call,mem_support_bind_iff] at hz
      obtain ⟨u,_,h⟩ := hz
      exact le_trans (Nat.le_succ j) (ih u.1 u.2.1 (j+1) h)

def clip (T : ℕ) (fallback : B) (z : B × ℕ) :=
  if T < z.2 then (fallback,T) else z

/-- The transformation preserves even the final counter up to the cap.
Only the *proof* compares with the full run. -/
theorem law (P : OracleComp (unifSpec + rerunSpec Q A) B) (fallback : B)
    (w : D.World) (j n : ℕ) :
    execute D run (stop n fallback P) w j =ᵈ
      clip (j+n) fallback <$> execute D run P w j := by
  induction P using OracleComp.inductionOn generalizing w j n with
  | pure b =>
    change execute D run (pure b) w j =ᵈ _
    simp [execute,clip]
  | query_bind t k ih =>
    cases t with
    | inl t =>
      change execute D run (liftM ((unifSpec + rerunSpec Q A).query (.inl t)) >>=
        fun u => stop n fallback (k u)) w j =ᵈ _
      rw [execute_free, execute_free, map_bind]
      exact EvalDistEq.bind_right _ fun u => ih u w j n
    | inr t =>
      cases n with
      | zero =>
        change execute D run (pure fallback) w j =ᵈ _
        have eq : clip (j+0) fallback <$>
            execute D run (liftM ((unifSpec + rerunSpec Q A).query (.inr t)) >>= k) w j =ᵈ
            (fun _ => (fallback,j)) <$>
            execute D run (liftM ((unifSpec + rerunSpec Q A).query (.inr t)) >>= k) w j := by
          refine EvalDistEq.of_forall_prEvent_eq fun pred => ?_
          rw [prEvent_map, prEvent_map]
          refine prEvent_congr_of_support _ _ _ fun z hz => ?_
          rw [execute_call,mem_support_bind_iff] at hz
          obtain ⟨u,_,hz⟩ := hz
          have hd := grows D run (k u.1) u.2.1 (j+1) z hz
          simp [clip,show j < z.2 from hd]
        refine EvalDistEq.trans ?_ eq.symm
        rw [map_eq_bind_pure_comp]
        simp only [execute,simulateQ_pure,StateT.run_pure,map_pure]
        exact (EvalDistEq.bind_const _ _).symm
      | succ n =>
        change execute D run (liftM ((unifSpec + rerunSpec Q A).query (.inr t)) >>=
          fun u => stop n fallback (k u)) w j =ᵈ _
        rw [execute_call, execute_call, map_bind, show j+n.succ = j+1+n by omega]
        exact EvalDistEq.bind_right _ fun u => ih u.1 u.2.1 (j+1) n

theorem attempt_law (P : OracleComp (unifSpec + rerunSpec Q A) B) (fallback : B)
    (n : ℕ) :
    D.attempt run (stop n fallback P) =ᵈ clip n fallback <$> D.attempt run P := by
  have same := law D run P fallback D.empty 0 n
  rw [Nat.zero_add] at same
  exact same

end RunLimit
end Socket.FirstAccepting
