-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedPluginCost
import Socket.Credential.RefreshedOpenings

/-! # Exact commitment cost for a whole family of unchanged predicates

The key-dependent and credential-specific proof components are
omitted in this comparison. All commitments and predicate proofs
are retained. The common public statement is fixed. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq
open Issue
variable (d : Description) (z : Stmt d)

variable (v : Values d) (a : Auxiliaries d) (w : Values d) (b : Auxiliaries d)
    (pay : Fin d.P → Bool)

noncomputable def commitmentTV : ℝ≥0∞ :=
  distance (d.c.shownVector (v ∘ z.committed)) (d.c.shownVector (w ∘ z.committed))

def showCommitments (out : Projection d) := (out.1,out.2.1)

theorem readAll :
    showCommitments d <$> law d z v a =ᵈ d.c.shownVector (v ∘ z.committed) := by
  simp only [showCommitments,law,visible,Commitment.shownVector,Commitment.exposed,
    map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def]
  refine EvalDistEq.bind_right d.c.setup fun u => ?_
  refine EvalDistEq.bind_right _ fun r => ?_
  exact EvalDistEq.bind_const _ _

theorem fullLower :
    commitmentTV d z v w ≤ distance (law d z v a) (law d z w b) := by
  let : MeasurableSpace (d.U × Vector d) := ⊤
  exact (measureETVDist_congr (readAll d z v a).symm (readAll d z w b).symm).trans_le
    (distance_map _ _ _)

theorem throughVector (ok : Agrees d z v a w b pay) (pad : d.R) :
    distance (hybrid d z v a pay (equalSlots d z v w) pad)
      (hybrid d z w b pay (equalSlots d z v w) pad) ≤
        commitmentTV d z v w := by
  let keep := equalSlots d z v w
  let K := fun y : d.U × Partial d => after d z v a pay y.1 y.2
  have H := (Session.postprocess (d.c.records keep pad (v ∘ z.committed))
    (d.c.records keep pad (w ∘ z.committed)) K).trans
    (d.c.opening_distance keep pad _ _ (fun _ h => of_decide_eq_true h)).le
  have E := funext (sameAfter d z v a w b pay ok)
  unfold hybrid
  rw [← E]
  simp only [Commitment.records,Commitment.exposed,bind_assoc,bind_map_left,K] at H
  exact H

theorem fullUpper (δ : Fin d.P → ℝ≥0∞) (ok : Agrees d z v a w b pay)
    (sim : Simulates d pay δ)
    (left : ValidAt d z v a pay) (right : ValidAt d z w b pay) :
    distance (law d z v a) (law d z w b) ≤
      Pays d pay δ + (commitmentTV d z v w) + Pays d pay δ := by
  let : MeasurableSpace (Projection d) := ⊤
  obtain ⟨u,_⟩ := support_nonempty d.c.setup
  obtain ⟨pad,_⟩ := support_nonempty (d.c.coins u)
  let keep := equalSlots d z v w
  have stable := covered d z v a w b pay ok
  refine (measureETVDist_triangle _ (hybrid d z w b pay keep pad) _).trans
    (add_le_add ?_ ?_)
  · exact (measureETVDist_triangle _ (hybrid d z v a pay keep pad) _).trans
      (add_le_add (near d z v a pay keep pad δ stable sim left)
        (throughVector d z v a w b pay ok pad))
  · rw [measureETVDist_comm]
    exact near d z w b pay keep pad δ stable sim right

/-- For the whole projected view, the exact hiding cost of the
commitment vector is a lower bound. Apart from this cost, only
the affected predicate proofs need local simulation. -/
theorem sandwich (k : Core d) (pk : d.PK) (s : d.A) (key : k.PK) (t : k.A)
    (δ : Fin d.P → ℝ≥0∞) (ok : Agrees d z v a w b pay)
    (sim : Simulates d pay δ)
    (left : ValidAt d z v a pay) (right : ValidAt d z w b pay) :
    let obs := distance (view d <$> d.protocol.honest () (z,pk) (v,s,a))
      (view (install d k) <$> (install d k).protocol.honest () (z,key) (w,t,b))
    commitmentTV d z v w ≤ obs ∧ obs ≤
      Pays d pay δ + commitmentTV d z v w + Pays d pay δ := by
  let : MeasurableSpace (Projection d) := ⊤
  have H := measureETVDist_congr (baseLaw d z v a pk s) (nextLaw d z w b k key t)
  exact ⟨(fullLower d z v a w b).trans H.ge,
    H.trans_le (fullUpper d z v a w b pay δ ok sim left right)⟩

/-- Equality when the selected inputs and auxiliary witnesses agree.
This covers arbitrarily many unused committed values changing and
requires no hiding, simulation or local correctness hypotheses. -/
theorem exactUnused (k : Core d) (pk : d.PK) (s : d.A) (key : k.PK) (t : k.A)
    (same : ∀ j l, v (z.committed (z.pick j l)) = w (z.committed (z.pick j l))) :
    distance (view d <$> d.protocol.honest () (z,pk) (v,s,a))
      (view (install d k) <$> (install d k).protocol.honest () (z,key) (w,t,a)) =
        commitmentTV d z v w := by
  obtain ⟨lo,hi⟩ := sandwich d z v a w a (fun _ => false) k pk s key t (fun _ => 0)
    (fun j _ => ⟨rfl,same j⟩) (fun _ h => by contradiction)
    (fun _ h => by contradiction) (fun _ h => by contradiction)
  simp only [Pays,ite_self,Finset.sum_const_zero,add_zero,zero_add] at hi
  exact le_antisymm hi lo

/-- Exact simulation of the affected roles also gives equality, even
if their selected messages differ. -/
theorem exactSimulated (k : Core d) (pk : d.PK) (s : d.A) (key : k.PK) (t : k.A)
    (ok : Agrees d z v a w b pay) (sim : Simulates d pay (fun _ => 0))
    (left : ValidAt d z v a pay) (right : ValidAt d z w b pay) :
    distance (view d <$> d.protocol.honest () (z,pk) (v,s,a))
      (view (install d k) <$> (install d k).protocol.honest () (z,key) (w,t,b)) =
        commitmentTV d z v w := by
  obtain ⟨lo,hi⟩ := sandwich d z v a w b pay k pk s key t (fun _ => 0) ok sim left right
  simp only [Pays,ite_self,Finset.sum_const_zero,add_zero,zero_add] at hi
  exact le_antisymm hi lo

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared
