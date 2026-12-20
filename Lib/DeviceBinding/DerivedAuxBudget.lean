-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DerivedAuxForward

namespace DeviceBinding.DerivedAuxiliary

open OracleComp OracleSpec Socket

/-- Count a selected auxiliary operation, while excluding every base query. -/
def auxCost {B U : Type} (count : U → Bool) : B ⊕ U → Bool
  | .inl _ => false
  | .inr t => count t

def targetRootCost {H U : Type} : (ℕ ⊕ H) ⊕ U → Bool
  | .inl (.inr _) => true
  | _ => false

variable {H Root Index Word U Out : Type} {aux : OracleSpec U}
variable [DecidableEq Root] [DecidableEq Index] [SampleableType Word] [Inhabited Word]

omit [DecidableEq Root] [DecidableEq Index] [SampleableType Word] [Inhabited Word] in
private theorem forwardBase_budget {A : Type}
    (pc : OracleComp (TupleSpec H Root Index Word) A)
    (count : ℕ ⊕ H → Bool)
    (p : (ℕ ⊕ H) ⊕ U → Bool)
    (hbase : ∀ t, p (.inl t) = count t)
    (n : ℕ) (hn : IsQueryBoundP pc (fun t => count t = true) n) :
    IsQueryBoundP (forwardBase (aux := aux) pc) (fun t => p t = true) n := by
  induction pc using OracleComp.inductionOn generalizing n with
  | pure _ => simp [forwardBase]
  | query_bind t next ih =>
      rw [isQueryBoundP_query_bind_iff] at hn
      simp only [forwardBase, simulateQ_bind, simulateQ_spec_query]
      rw [isQueryBoundP_query_bind_iff]
      refine ⟨by simpa only [hbase] using hn.1, fun v => ?_⟩
      have hv := ih v _ (hn.2 v)
      simpa only [hbase, forwardBase] using hv

private theorem baseTranslate_root_step (t : (TwoSpec H Root Index Word).Domain)
    (st : TranslationCache Root Index Word) :
    IsQueryBoundP ((Socket.translateImpl t).run st) (fun u => u.isRight = true)
      (if rootCost t = true then 1 else 0) := by
  cases t with
  | inl t =>
      cases t with
      | inl n =>
          rw [Socket.Derived.translateImpl_run_coin]
          exact isQueryBoundP_bind (m := 0)
            ((isQueryBoundP_query_iff _ _ 0).2 (fun hc => by simp at hc))
            (fun _ _ => isQueryBoundP_pure _ _ 0)
      | inr h =>
          rw [Socket.Derived.translateImpl_run_root]
          exact isQueryBoundP_bind (m := 0)
            ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
            (fun _ _ => isQueryBoundP_pure _ _ 0)
  | inr ri =>
      obtain ⟨r, i⟩ := ri
      rw [Socket.Derived.translateImpl_run_deriv]
      cases st.1 r with
      | some row => simp [rootCost]
      | none =>
          cases st.2 (r, i) with
          | some w => simp [rootCost]
          | none =>
              simp only [rootCost, Bool.false_eq_true, ite_false]
              exact isQueryBoundP_bind (m := 0) (isQueryBoundP_liftM_isRight ($ᵗ Word))
                (fun _ _ => isQueryBoundP_pure _ _ 0)

/-- Only source root queries become tuple queries. A raw derivation miss uses
the original translation's local coins. -/
theorem forward_root_budget (p : OracleComp (Source H Root Index Word aux) Out)
    (n : ℕ) (h : IsQueryBoundP p (fun t => baseCost rootCost t = true) n) :
    IsQueryBoundP (forward p) (fun t => targetRootCost t = true) n := by
  unfold forward
  rw [isQueryBoundP_map_iff]
  apply IsQueryBoundP.simulateQ_run_StateT_of_step h
  intro t st
  cases t with
  | inl t =>
      exact forwardBase_budget ((Socket.translateImpl t).run st) Sum.isRight
        targetRootCost (fun x => by cases x <;> rfl) _ (baseTranslate_root_step t st)
  | inr t =>
      change IsQueryBoundP ((forwardImpl (.inr t) :
        StateT (TranslationCache Root Index Word) (OracleComp (Target H Root Index Word aux)) _).run st) _ 0
      rw [forwardImpl, StateT.run_lift]
      exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 0).2 (fun h => by simp [targetRootCost] at h))
        (fun _ _ => isQueryBoundP_pure _ _ 0)

/-- Translation preserves the selected auxiliary budget, including the
signing-query count. No translated base operation enters the auxiliary port. -/
theorem forward_aux_budget (p : OracleComp (Source H Root Index Word aux) Out)
    (count : U → Bool) (n : ℕ) (h : IsQueryBoundP p (fun t => auxCost count t = true) n) :
    IsQueryBoundP (forward p) (fun t => auxCost count t = true) n := by
  unfold forward
  rw [isQueryBoundP_map_iff]
  apply IsQueryBoundP.simulateQ_run_StateT_of_step h
  intro t st
  cases t with
  | inl t =>
      exact forwardBase_budget ((Socket.translateImpl t).run st) (fun _ => false)
        (auxCost count) (fun _ => rfl) 0 (by
          simp)
  | inr t =>
      change IsQueryBoundP ((forwardImpl (.inr t) :
        StateT (TranslationCache Root Index Word) (OracleComp (Target H Root Index Word aux)) _).run st)
        (fun u => auxCost count u = true) (if count t = true then 1 else 0)
      rw [forwardImpl, StateT.run_lift]
      by_cases ht : count t = true
      · simp only [ht, ite_true]
        exact isQueryBoundP_bind (m := 0)
          ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
          (fun _ _ => isQueryBoundP_pure _ _ 0)
      · simp only [ht]
        exact isQueryBoundP_bind (m := 0)
          ((isQueryBoundP_query_iff _ _ 0).2 (fun h => (ht h).elim))
          (fun _ _ => isQueryBoundP_pure _ _ 0)

end DeviceBinding.DerivedAuxiliary
