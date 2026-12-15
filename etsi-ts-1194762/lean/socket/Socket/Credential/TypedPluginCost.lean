-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedPluginSwap
import Socket.Credential.ApproximateBlinding
import Socket.Credential.TypedVisibleCommitment

/-! # Statistical hiding during a change of credential

Pay once per committed position for the distance between two
single commitments under the same public parameter distribution.
A changed predicate pays for the two local simulations separately.
No conditional independence of the roles given just the projected
proofs is needed. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq
open Issue
variable (d : Description) (z : Stmt d)

variable (v : Values d) (a : Auxiliaries d) (w : Values d) (b : Auxiliaries d)
    (pay : Fin d.P → Bool)

noncomputable def slotCost (i : Fin d.N) : ℝ≥0∞ :=
  distance (d.c.single (v (z.committed i))) (d.c.single (w (z.committed i)))

theorem throughSlots (ok : Agrees d z v a w b pay) (pad : d.R) :
    distance (hybrid d z v a pay (equalSlots d z v w) pad)
      (hybrid d z w b pay (equalSlots d z v w) pad) ≤
        ∑ i, slotCost d z v w i := by
  let keep := equalSlots d z v w
  let K := fun y : d.U × Partial d => after d z v a pay y.1 y.2
  have H := (Session.postprocess (d.c.records keep pad (v ∘ z.committed))
    (d.c.records keep pad (w ∘ z.committed)) K).trans
    (d.c.vectorPayment keep pad _ _ (fun _ h => of_decide_eq_true h))
  have E := funext (sameAfter d z v a w b pay ok)
  unfold hybrid
  rw [← E]
  simp only [Commitment.records,Commitment.exposed,bind_assoc,bind_map_left,K] at H
  exact H

theorem lawDistance (δ : Fin d.P → ℝ≥0∞) (ok : Agrees d z v a w b pay)
    (sim : Simulates d pay δ)
    (left : ValidAt d z v a pay) (right : ValidAt d z w b pay) :
    distance (law d z v a) (law d z w b) ≤
      Pays d pay δ + (∑ i, slotCost d z v w i) + Pays d pay δ := by
  let : MeasurableSpace (Projection d) := ⊤
  obtain ⟨u,_⟩ := support_nonempty d.c.setup
  obtain ⟨pad,_⟩ := support_nonempty (d.c.coins u)
  let keep := equalSlots d z v w
  have stable := covered d z v a w b pay ok
  refine (measureETVDist_triangle _ (hybrid d z w b pay keep pad) _).trans
    (add_le_add ?_ ?_)
  · exact (measureETVDist_triangle _ (hybrid d z v a pay keep pad) _).trans
      (add_le_add (near d z v a pay keep pad δ stable sim left)
        (throughSlots d z v a w b pay ok pad))
  · rw [measureETVDist_comm]
    exact near d z w b pay keep pad δ stable sim right

/-- Only changed predicate inputs need a privacy premise. An unchanged
committed attribute costs zero. An unselected changed attribute may
still be visible through its commitment. -/
theorem statistical (k : Core d) (pk : d.PK) (s : d.A) (key : k.PK) (t : k.A)
    (δ : Fin d.P → ℝ≥0∞) (ok : Agrees d z v a w b pay)
    (sim : Simulates d pay δ)
    (left : ValidAt d z v a pay) (right : ValidAt d z w b pay) :
    distance (view d <$> d.protocol.honest () (z,pk) (v,s,a))
      (view (install d k) <$> (install d k).protocol.honest () (z,key) (w,t,b)) ≤
        Pays d pay δ + (∑ i, slotCost d z v w i) + Pays d pay δ := by
  let : MeasurableSpace (Projection d) := ⊤
  exact (measureETVDist_congr (baseLaw d z v a pk s) (nextLaw d z w b k key t)).trans_le
    (lawDistance d z v a w b pay δ ok sim left right)


/-- The public parameters and one commitment can be read from either
shared view without knowing which credential produced it. -/
theorem slotLower (k : Core d) (pk : d.PK) (s : d.A) (key : k.PK) (t : k.A)
    (i : Fin d.N) :
    slotCost d z v w i ≤ distance (view d <$> d.protocol.honest () (z,pk) (v,s,a))
      (view (install d k) <$> (install d k).protocol.honest () (z,key) (w,t,b)) := by
  let : MeasurableSpace (d.U × d.G) := ⊤
  let read := fun x : Projection d => (x.1,x.2.1 i)
  have D := distance_map read (view d <$> d.protocol.honest () (z,pk) (v,s,a))
    (view (install d k) <$> (install d k).protocol.honest () (z,key) (w,t,b))
  have E : read <$> (view (install d k) <$>
      (install d k).protocol.honest () (z,key) (w,t,b)) =
      Visible.see (install d k) i <$> (install d k).protocol.honest () (z,key) (w,t,b) := by
    change (fun x : Projection (install d k) => (x.1,x.2.1 i)) <$>
      (view (install d k) <$> (install d k).protocol.honest () (z,key) (w,t,b)) = _
    rw [Functor.map_map]
    rfl
  rw [E,Functor.map_map] at D
  exact (measureETVDist_congr (Visible.real d z pk (v,s,a) i).symm
    (Visible.real (install d k) z key (w,t,b) i).symm).trans_le D

/-- If all predicate inputs agree and only one committed message may
differ, distinguishability equals that one public commitment distance.
There is no local zero-knowledge assumption, even on the credential. -/
theorem oneSlot (k : Core d) (pk : d.PK) (s : d.A) (key : k.PK) (t : k.A)
    (i : Fin d.N)
    (rest : ∀ j, j ≠ i → v (z.committed j) = w (z.committed j))
    (unused : ∀ j l, z.pick j l ≠ i) :
    distance (view d <$> d.protocol.honest () (z,pk) (v,s,a))
      (view (install d k) <$> (install d k).protocol.honest () (z,key) (w,t,a)) =
        slotCost d z v w i := by
  refine le_antisymm ?_ (slotLower d z v a w a k pk s key t i)
  have H := statistical d z v a w a (fun _ => false) k pk s key t (fun _ => 0)
    (fun j _ => ⟨rfl,fun l => rest _ (unused j l)⟩) (fun _ h => by contradiction)
    (fun _ h => by contradiction) (fun _ h => by contradiction)
  simp only [Pays,ite_self,Finset.sum_const_zero,add_zero,zero_add] at H
  refine H.trans (le_of_eq ?_)
  refine Finset.sum_eq_single i ?_ (by simp)
  intro j _ hj
  rw [slotCost,rest j hj,distance_self]

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared
