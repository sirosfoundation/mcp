-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.FreshSigner

/-! The public-law comparison includes the entire successful raw log,
phase-one state and cache. The bound counts even policy refusals. -/

open OracleComp OracleSpec
namespace Socket.Credential.FreshSigner
variable {F A B D : Type} {L : ℕ} {I : Scheme F L} (J : FreshSigner I A B D)
variable {Msg H Chal : Type} [DecidableEq H] [SampleableType Chal]
variable (k : I.Key) (enc : Msg → F) (ok : (Fin L → Msg) → Prop)

open Classical in
noncomputable def onlinePhase :
    QueryImpl (Phase1Spec H Chal B A Msg L) (StateT (Cache H Chal × List (Fin L → Msg)) ProbComp) :=
  fun i => match i with
    | .inl h => fun ⟨σ,log⟩ => do
        let (r,σ') ← (roImpl h).run σ
        pure (r,σ',log)
    | .inr M => fun ⟨σ,log⟩ =>
        if ok M then do
          let d ← J.draw k
          let r := J.returns k d (enc ∘ M)
          pure (r,σ,Machine.record M r log)
        else pure (none,σ,log)

theorem onlinePhase_law (cap : ℕ) {α β : Type}
    (P : OracleComp (Phase1Spec H Chal B A Msg L) α)
    (n : ℕ) (hq : IsQueryBoundP P (fun q => q.isRight = true) n)
    (σ : Cache H Chal) (log : List (Fin L → Msg))
    (finish : α → Cache H Chal → List (Fin L → Msg) → ProbComp β) :
    (do
      let t ← J.tape k n
      let z ← (simulateQ ((J.install cap).phase k enc ok) P).run (σ,t,log)
      finish z.1 z.2.1 z.2.2.2) =ᵈ
    (do
      let z ← (simulateQ (J.onlinePhase k enc ok) P).run (σ,log)
      finish z.1 z.2.1 z.2.2) := by
  classical
  induction P using OracleComp.inductionOn generalizing n σ log with
  | pure x =>
    simp only [simulateQ_pure,StateT.run_pure,pure_bind]
    exact EvalDistEq.bind_const _ _
  | query_bind i f ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    simp only [simulateQ_bind,StateT.run_bind,simulateQ_spec_query,bind_assoc]
    rcases i with c | m
    · simp only [Machine.phase,onlinePhase,StateT.run,bind_assoc,pure_bind]
      refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
      exact EvalDistEq.bind EvalDistEq.rfl fun x => ih x.1 n (by simpa using hq.2 x.1) x.2 log
    · have hpos : 0 < n := by simpa using hq.1
      by_cases good : ok m
      · cases n with
        | zero => omega
        | succ n =>
          simp only [tape,Machine.phase,onlinePhase,StateT.run,ite_eq_left good,bind_assoc,pure_bind,call]
          exact EvalDistEq.bind EvalDistEq.rfl fun d =>
            ih _ n (by simpa using hq.2 (J.returns k d (enc ∘ m))) _ _
      · simp only [Machine.phase,onlinePhase,StateT.run,ite_eq_right good,pure_bind]
        exact ih none n ((show IsQueryBoundP (f none) _ (n-1) from by simpa using hq.2 none).mono
          (Nat.sub_le n 1)) σ log

end Socket.Credential.FreshSigner
