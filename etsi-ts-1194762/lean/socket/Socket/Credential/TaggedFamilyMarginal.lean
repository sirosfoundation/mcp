-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TaggedFamilyTable

/-! # A role's actual reply from any initial table

Although a row may repeat an address, each marginal is a single lazy
lookup against the starting cache. There is no claim of independence.
-/

namespace Socket.Credential.TaggedFamily
open OracleComp OracleSpec ENNReal

variable {n : ℕ} {H R : Type} [DecidableEq H] [SampleableType R]
    (σ : Cache H R)

theorem first_word (a : Fin (n+1) → H) :
    (fun z => z.1 0) <$> reads σ a =ᵈ Prod.fst <$> (roStep (a 0)).run σ := by
  rw [reads_succ]
  simp only [map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def,Fin.cons_zero]
  exact EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_const _ _

theorem same_word (a : Fin n → H) (i j : Fin n) (eq : a i = a j) :
    (fun z => z.1 i) <$> reads σ a = (fun z => z.1 j) <$> reads σ a := by
  rw [map_eq_bind_pure_comp,map_eq_bind_pure_comp]
  refine bind_congr_of_forall_mem_support _ fun z hz => ?_
  have stored := (WordReader.collect_run_support a σ hz).1
  have E := stored i
  rw [eq,stored j] at E
  simp only [Function.comp_def,Option.some.inj E]

theorem lookup (τ : Cache H R) (h : H) (equal : τ h = σ h) :
    Prod.fst <$> (roStep h).run τ = Prod.fst <$> (roStep h).run σ := by
  cases eq : σ h with
  | none =>
    rw [roStep_run_fresh _ _ (equal.trans eq),roStep_run_fresh _ _ eq,Functor.map_map,
      Functor.map_map]
  | some a =>
    rw [Socket.Derived.roStep_run_cached _ _ (equal.trans eq),
      Socket.Derived.roStep_run_cached _ _ eq,map_pure,map_pure]

theorem marginal (a : Fin n → H) (i : Fin n) :
    (fun z => z.1 i) <$> reads σ a =ᵈ Prod.fst <$> (roStep (a i)).run σ := by
  induction n generalizing σ with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact first_word σ a
    | succ i =>
      by_cases same : a i.succ = a 0
      · rw [same_word σ a i.succ 0 same,same]
        exact first_word σ a
      · rw [reads_succ]
        cases old : σ (a 0) with
        | some x =>
          rw [Socket.Derived.roStep_run_cached _ _ old,pure_bind]
          simp only [map_bind,map_pure,Fin.cons_succ]
          simpa only [map_eq_bind_pure_comp,Function.comp_def] using ih σ (fun k => a k.succ) i
        | none =>
          rw [roStep_run_fresh _ _ old,bind_map_left,map_bind]
          refine EvalDistEq.trans ?_ (EvalDistEq.bind_const ($ᵗ R) _)
          refine EvalDistEq.bind_right _ fun x => ?_
          simp only [map_bind,map_pure,Fin.cons_succ]
          rw [← lookup σ (Function.update σ (a 0) (some x)) (a i.succ)
            (Function.update_of_ne same _ _)]
          simpa only [map_eq_bind_pure_comp,Function.comp_def] using
            ih (Function.update σ (a 0) (some x)) (fun k => a k.succ) i

end Socket.Credential.TaggedFamily
