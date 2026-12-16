-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedRelayCoupling

/-! # Conditional transfer of knowledge from the earlier whole protocol

The old reader covers an actual translated prover, including its
structured coins. The new reader can use one independently sampled
old core parameter. No predicate reader is invoked. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Relay

open Independent OracleComp OracleSpec ENNReal
open Issue

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable (d : Description) (k : Core d) (f : Convert d k)
variable {T : Type} (p : Writer (install d k) T)
    (a : PrefixView.CoreRules (install d k)) (b : PublicRules d)

local notation "new" => (install d k)

/-- Program requirements for one prover. The implementation is chosen
before applying the earlier whole-system knowledge theorem. The final
reader class can constrain the actual assembly algorithm. -/
structure Programs (admit : Reader new T → Prop) : Prop where
  client : a.prover _ (localProver new p)
  seed : ∀ e, a.reader _ (localProver new p) e →
    ∃ r : Seeded new T, Realizes new r e ∧ b.prover _ (prior d k f p r) ∧
      ∀ y, b.reader _ (prior d k f p r) y → admit (joined d k r y)

/-- The certificate-level statement can be used without choosing a
restriction on the final reader. Both input games retain their classes. -/
structure Allowed : Prop where
  client : a.prover _ (localProver new p)
  seed : ∀ e, a.reader _ (localProver new p) e →
    ∃ r : Seeded new T, Realizes new r e ∧ b.prover _ (prior d k f p r)

variable (α ε : ℝ≥0∞)

theorem eligible (admit : Reader new T → Prop)
    (agree : Compatible d k f) (closed : Programs d k f p a b admit)
    (core : (cd new).Knowledge (pure ()) a α)
    (old : d.task.Knowledge (pure ()) b ε) :
    ∃ e : Reader new T, admit e ∧ fee new p e ≤ α + ε := by
  obtain ⟨e,good,first⟩ := core _ _ closed.client
  obtain ⟨r,law,ok,usable⟩ := closed.seed e good
  obtain ⟨y,read,second⟩ := old _ _ ok
  exact ⟨_,usable y read,(cost d k f p r y agree e law).trans (add_le_add first second)⟩

theorem recover (agree : Compatible d k f) (closed : Allowed d k f p a b)
    (core : (cd new).Knowledge (pure ()) a α)
    (old : d.task.Knowledge (pure ()) b ε) :
    ∃ e : Reader new T, fee new p e ≤ α + ε := by
  have ok : Programs d k f p a b (fun _ => True) := by
    refine ⟨closed.client,?_⟩
    intro e he
    obtain ⟨r,law,priorOk⟩ := closed.seed e he
    exact ⟨r,law,priorOk,fun _ _ => trivial⟩
  obtain ⟨e,_,h⟩ := eligible d k f p a b α ε _ agree ok core old
  exact ⟨e,h⟩

variable (j : PublicRules (install d k))

def Closed : Prop :=
  ∀ T (p : Writer new T), j.prover _ p →
    Programs d k f p a b (fun e => j.reader T p (forget new e))

/-- Chosen statements and proofs in the actual typed knowledge game.
Every admitted target prover gets one admitted reader. -/
theorem knowledge (agree : Compatible d k f) (closed : Closed d k f a b j)
    (core : (cd new).Knowledge (pure ()) a α)
    (old : d.task.Knowledge (pure ()) b ε) :
    (new).task.Knowledge (pure ()) j (α + ε) := by
  intro D q ok
  obtain ⟨e,he,bound⟩ := eligible d k f q a b α ε _ agree (closed D q ok) core old
  exact ⟨_,he,(forget_error new q e).trans bound⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Relay
