-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.Machine

/-! # A private, independent signing draw for each forwarded call

The issuer initialises one unobservable tape at setup. A refusal by the
signer consumes one ticket. A caller denied by the admission policy never
gets forwarded. Truncation matters only when the call budget is exceeded.
-/

open OracleComp OracleSpec
namespace Socket.Credential

structure FreshSigner {F : Type} {L : ℕ} (I : Scheme F L) (A B D : Type) where
  keyGen : ProbComp I.Key
  draw : I.Key → ProbComp D
  reply : I.Key → I.Domain → D → (Fin L → F) → Option (A × B)

namespace FreshSigner
variable {F A B D : Type} {L : ℕ} {I : Scheme F L} (J : FreshSigner I A B D)

def tape (k : I.Key) : ℕ → ProbComp (List D)
  | 0 => pure []
  | n+1 => do
    let d ← J.draw k
    let t ← tape k n
    pure (d :: t)

def install (cap : ℕ) : Machine I A B (List D) where
  keyGen := J.keyGen
  initial k := J.tape k cap
  step k dom t m := match t with
    | [] => (none, [])
    | d :: ds => (J.reply k dom d m, ds)

abbrev returns (k : I.Key) (d : D) (v : Fin L → F) :=
  J.reply k (I.domain (I.pk k)) d v

theorem call (cap : ℕ) (k : I.Key) (d : D) (ds : List D) (v : Fin L → F) :
    (J.install cap).call k (d :: ds) v = (J.returns k d v,ds) := rfl

theorem two_draws (k : I.Key) (cap n : ℕ) (u v : Fin L → F) :
    (do
      let t ← J.tape k (n+2)
      let a := (J.install cap).call k t u
      let b := (J.install cap).call k a.2 v
      pure (a.1,b)) =
    (do
      let x ← J.draw k
      let y ← J.draw k
      let t ← J.tape k n
      pure (J.returns k x u,J.returns k y v,t)) := by
  simp only [tape,bind_assoc,pure_bind,call]

/-- Challenger that samples only when the public client forwards a request. -/
def online (k : I.Key) :
    QueryImpl (unifSpec + Issuance.Send F A B L) (StateT (List (Fin L → F)) ProbComp) :=
  fun i => match i with
    | .inl n => StateT.lift (liftM (unifSpec.query n))
    | .inr m => fun log => do
        let d ← J.draw k
        let r := J.returns k d m
        pure (r, Machine.record m r log)

theorem online_law (k : I.Key) (cap : ℕ) {α β : Type}
    (P : OracleComp (unifSpec + Issuance.Send F A B L) α)
    (n : ℕ) (hq : IsQueryBoundP P (· matches .inr _) n)
    (log : List (Fin L → F)) (finish : α → List (Fin L → F) → ProbComp β) :
    (do
      let t ← J.tape k n
      let z ← (simulateQ ((J.install cap).signImpl k) P).run (t,log)
      finish z.1 z.2.2) =ᵈ
    (do
      let z ← (simulateQ (J.online k) P).run log
      finish z.1 z.2) := by
  induction P using OracleComp.inductionOn generalizing n log with
  | pure x =>
    simp only [simulateQ_pure,StateT.run_pure,pure_bind]
    exact EvalDistEq.bind_const _ _
  | query_bind i f ih =>
    rw [isQueryBoundP_query_bind_iff] at hq
    simp only [simulateQ_bind,StateT.run_bind,simulateQ_spec_query,bind_assoc]
    rcases i with c | m
    · simp only [Machine.signImpl,online,StateT.run,StateT.lift,bind_assoc,pure_bind]
      refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
      exact EvalDistEq.bind EvalDistEq.rfl fun x => ih x n (by simpa using hq.2 x) log
    · have hpos : 0 < n := by simpa using hq.1
      cases n with
      | zero => omega
      | succ n =>
        simp only [tape,Machine.signImpl,online,StateT.run,bind_assoc,pure_bind,call]
        exact EvalDistEq.bind EvalDistEq.rfl fun d =>
          ih _ n (by simpa using hq.2 (J.returns k d m)) _

end FreshSigner
end Socket.Credential
