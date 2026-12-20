-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.RunLimit

/-! # Preserve a first lookup when limiting the remainder -/

open OracleComp OracleSpec Rewinding AnswerTape
namespace Socket.FirstAccepting.RunLimit
open Star

variable {Q A B C : Type}
variable {ι σ : Type} {spec : OracleSpec ι} {init : ProbComp σ}
    {impl : QueryImpl spec (StateT σ ProbComp)}
    (D : ResetPolicy init impl) (run : Q → OracleComp spec A)

theorem execute_draw (draw : ProbComp C) (k : C → OracleComp (unifSpec + rerunSpec Q A) B)
    (w : D.World) (j : ℕ) :
    execute D run (liftComp draw (unifSpec + rerunSpec Q A) >>= k) w j =
      draw >>= fun u => execute D run (k u) w j := by
  simp only [execute, simulateQ_bind, StateT.run_bind, QueryImpl.simulateQ_add_liftComp_left,
    coins_run_any, bind_map_left, map_bind]

theorem execute_finish (p : OracleComp (unifSpec + rerunSpec Q A) B) (f : B → C)
    (w : D.World) (j : ℕ) :
    execute D run (p >>= fun x => pure (f x)) w j =
      (fun z => (f z.1,z.2)) <$> execute D run p w j := by
  simp only [execute, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
    map_bind, map_pure, Functor.map_map]
  rw [map_eq_bind_pure_comp]
  rfl

theorem draw_bound (draw : ProbComp C) (k : C → OracleComp (unifSpec + rerunSpec Q A) B)
    (n : ℕ) (h : ∀ c, IsQueryBoundP (k c) (fun q => q.isRight = true) n) :
    IsQueryBoundP (liftComp draw (unifSpec + rerunSpec Q A) >>= k)
      (fun q => q.isRight = true) n := by
  induction draw using OracleComp.inductionOn with
  | pure c => simpa using h c
  | query_bind t g ih =>
    simp only [liftComp_bind, liftComp_query, bind_assoc]
    change IsQueryBoundP (liftM ((unifSpec + rerunSpec Q A).query (.inl t)) >>= _) _ n
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (by simp), fun u => by simpa using ih u⟩

def keepOriginal (T : ℕ) (z : (B × Option C) × ℕ) :=
  if T < z.2 then ((z.1.1, none),T) else z


end Socket.FirstAccepting.RunLimit
