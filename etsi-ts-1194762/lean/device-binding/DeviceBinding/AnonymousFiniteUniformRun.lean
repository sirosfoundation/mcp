-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPhysicalPoolLaw
import Socket.Proofs.Derived.Coord

namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec
namespace FiniteTable
open Signing.Table
variable {K V A : Type} [Fintype K] [DecidableEq K] [Fintype V] [SampleableType V]

def extending (c : Cache K V) (f : K → V) (k : K) := (c k).getD (f k)

omit [Fintype K] [Fintype V] [SampleableType V] in
private theorem updateUnused (c : Cache K V) (f : K → V) (k : K) (v : V) (fresh : c k = none) :
    extending (Function.update c k (some v)) f = extending c (Function.update f k v) := by
  funext j
  by_cases same : j = k <;> simp_all [extending,Function.update_of_ne]

/-- A finite raw oracle still samples its own unbiased private coins. Only
public answers are presampled, and every pre-existing cache hit is retained. -/
theorem uniformRun (P : OracleComp (Spec K V) A) (c : Cache K V) :
    (do let f ← $ᵗ (K → V)
        simulateQ (fixed (extending c f)) P) =ᵈ run (fun _ => $ᵗ V) P c := by
  induction P using OracleComp.inductionOn generalizing c with
  | pure a =>
    simp [run]
    exact OracleComp.EvalDistEq.map_const _ _
  | query_bind q next ih =>
    cases q with
    | inl n =>
      have step : run (K := K) (fun _ => $ᵗ V) ((Spec K V).query (.inl n) >>= next) c =
          (liftM (unifSpec.query n) : ProbComp _) >>= fun b => run (fun _ => $ᵗ V) (next b) c := by
        simp [run,impl,StateT.run_bind,StateT.run_lift,map_bind]
      rw [step]
      simp only [simulateQ_bind,simulateQ_spec_query,fixed]
      refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
      apply _root_.EvalDistEq.bind_right
      exact fun b => ih b c
    | inr k =>
      cases hit : c k with
      | some v =>
        have step : run (K := K) (fun _ => $ᵗ V) ((Spec K V).query (.inr k) >>= next) c =
            run (fun _ => $ᵗ V) (next v) c := by
          have one : (impl (fun _ : K => $ᵗ V) (.inr k)).run c = pure (v,c) := by
            change (match c k with | some u => pure (u,c) | none => (fun b => (b,Function.update c k (some b))) <$> ($ᵗ V)) = _
            simp only [hit]
          simp only [run,simulateQ_bind,simulateQ_spec_query,StateT.run_bind,one,pure_bind]
        rw [step]
        simp only [simulateQ_bind,simulateQ_spec_query,fixed,extending,hit,Option.getD_some,pure_bind]
        exact ih v c
      | none =>
        have step : run (K := K) (fun _ => $ᵗ V) ((Spec K V).query (.inr k) >>= next) c =
            ($ᵗ V) >>= fun v => run (fun _ => $ᵗ V) (next v) (Function.update c k (some v)) := by
          have one : (impl (fun _ : K => $ᵗ V) (.inr k)).run c =
              (fun b => (b,Function.update c k (some b))) <$> ($ᵗ V) := by
            change (match c k with | some u => pure (u,c) | none => (fun b => (b,Function.update c k (some b))) <$> ($ᵗ V)) = _
            simp only [hit]
          simp only [run,simulateQ_bind,simulateQ_spec_query,StateT.run_bind,one,map_bind,bind_map_left]
        rw [step]
        simp only [simulateQ_bind,simulateQ_spec_query,fixed,extending,hit,Option.getD_none,pure_bind]
        let go (z : (K → V) × V) := simulateQ (fixed (extending c z.1)) (next z.2)
        have law := ((Socket.Derived.coord_split (SubI := V) k).bind_left go).symm
        simp only [bind_assoc,pure_bind] at law
        refine law.trans ?_
        apply _root_.EvalDistEq.bind_right
        intro v
        have eq : (fun f => go (Function.update f k v,v)) =
            (fun f => simulateQ (fixed (extending (Function.update c k (some v)) f)) (next v)) := by
          funext f
          rw [updateUnused c f k v hit]
        rw [eq]
        exact ih v _

end FiniteTable
end DeviceBinding.AnonymousEnrollment
