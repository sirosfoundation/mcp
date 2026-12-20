-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedPluginView
import Socket.Credential.RetainedBlinding

/-! # Hybrid argument for changing a set of predicate witnesses

Replace only the selected proof responses and their setup by local
simulators. Unselected proofs can be arbitrary. Their true inputs
are recovered from retained openings. Opening a coordinate for two
unchanged predicates uses exactly the same randomizer in both. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq
open Issue
variable (d : Description) (z : Stmt d)

variable (v : Values d) (a : Auxiliaries d) (pay : Fin d.P → Bool)
    (keep : Fin d.N → Bool) (pad : d.R)

abbrev Partial := Fin d.N → d.G × d.R

def mask (u : d.U) (r : Tape d) : Partial d :=
  d.c.record keep pad u (v ∘ z.committed) r

def atPort (u : d.U) (f : Partial d) (j : Fin d.P) : ProbComp (Local d j) :=
  if pay j then fake d z u (Prod.fst ∘ f) j
  else honest d z v a u (Prod.fst ∘ f) (Prod.snd ∘ f) j

def after (u : d.U) (f : Partial d) : ProbComp (Projection d) :=
  visible d u (Prod.fst ∘ f) (atPort d z v a pay u f)

def hybrid : ProbComp (Projection d) := do
  let u ← d.c.setup
  let r ← d.c.tape d.N u
  after d z v a pay u (mask d z v keep pad u r)

def Covered : Prop :=
  ∀ j, pay j = false → ∀ k, keep (z.pick j k) = true

noncomputable def Pays (δ : Fin d.P → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ j, if pay j then δ j else 0

def Simulates (δ : Fin d.P → ℝ≥0∞) : Prop :=
  ∀ j, pay j = true → (pluginSystems d.c d.phi d.plugins j).proof.Private (δ j)

def ValidAt : Prop := ∀ j, pay j = true → Holds d z v a j

theorem kept (u : d.U) (r : Tape d) (j : Fin d.P)
    (untouched : pay j = false) (covered : Covered d z pay keep) :
    atPort d z v a pay u (mask d z v keep pad u r) j =
      honest d z v a u (commitments d z v u r) r j := by
  have E : evidence d z v a (Prod.snd ∘ mask d z v keep pad u r) j =
      evidence d z v a r j := by
    refine Prod.ext (funext fun l => Prod.ext rfl ?_) rfl
    change (if keep (z.pick j l) then r (z.pick j l) else pad) = _
    rw [covered j untouched l]
    rfl
  rw [atPort,untouched]
  simp only [Bool.false_eq_true,ite_false,honest,E]
  rfl

theorem near (δ : Fin d.P → ℝ≥0∞) (covered : Covered d z pay keep)
    (sim : Simulates d pay δ) (ok : ValidAt d z v a pay) :
    distance (law d z v a) (hybrid d z v a pay keep pad) ≤ Pays d pay δ := by
  have local_step (u : d.U) (r : Tape d) :
      distance
        (visible d u (commitments d z v u r) (honest d z v a u (commitments d z v u r) r))
        (after d z v a pay u (mask d z v keep pad u r)) ≤ Pays d pay δ := by
    refine (distance_map (fun y => (u,commitments d z v u r,y))
      (packages (honest d z v a u (commitments d z v u r) r))
      (packages (atPort d z v a pay u (mask d z v keep pad u r)))).trans ?_
    refine packages_distance _ _ (fun j => if pay j then δ j else 0) ?_
    intro j
    cases same : pay j with
    | false =>
      rw [kept d z v a pay keep pad u r j same covered,distance_self]
      exact zero_le
    | true =>
      rw [atPort,same]
      exact atRole d z v a j (ok j same) u r (δ j) (sim j same)
  unfold law hybrid
  refine (distance_bind _ _ _ _ (le_of_eq (distance_self _))
    (b := Pays d pay δ) ?_).trans (zero_add _).le
  intro u
  refine (distance_bind _ _ _ _ (le_of_eq (distance_self _))
    (b := Pays d pay δ) (local_step u)).trans (zero_add _).le

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared
