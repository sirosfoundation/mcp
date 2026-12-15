-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedPluginHybrid

/-! # The price of changing hidden values during credential replacement

The two presentations use the same public request and context.
For predicates retaining their selected messages and witnesses
there is no privacy hypothesis. For the other predicates use local
simulation twice. The compared view includes the common public
parameters, every commitment and every predicate setup and proof.
It omits both credentials, their proof parameters and the issuers. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq
open Issue
variable (d : Description) (z : Stmt d)

variable (v : Values d) (a : Auxiliaries d) (w : Values d) (b : Auxiliaries d)
    (pay : Fin d.P → Bool)

def Agrees : Prop :=
  ∀ j, pay j = false → a j = b j ∧
    ∀ l, v (z.committed (z.pick j l)) = w (z.committed (z.pick j l))

def equalSlots (j : Fin d.N) : Bool :=
  decide (v (z.committed j) = w (z.committed j))

theorem covered (ok : Agrees d z v a w b pay) :
    Covered d z pay (equalSlots d z v w) := by
  intro j hj l
  exact decide_eq_true ((ok j hj).2 l)

theorem sameAfter (ok : Agrees d z v a w b pay) (u : d.U) :
    after d z v a pay u = after d z w b pay u := by
  funext f
  refine congrArg (visible d u (Prod.fst ∘ f)) ?_
  funext j
  unfold atPort
  cases h : pay j with
  | true => rfl
  | false =>
    have E : evidence d z v a (Prod.snd ∘ f) j = evidence d z w b (Prod.snd ∘ f) j :=
      Prod.ext (funext fun l => Prod.ext ((ok j h).2 l) rfl) (ok j h).1
    simp only [honest,E]

theorem sameHybrid (ok : Agrees d z v a w b pay) (hide : d.c.PublicHiding)
    (pad : d.R) :
    hybrid d z v a pay (equalSlots d z v w) pad =ᵈ
      hybrid d z w b pay (equalSlots d z v w) pad := by
  refine EvalDistEq.bind_congr_of_support d.c.setup fun u hu => ?_
  have eq := d.c.retained (equalSlots d z v w) pad u hide hu (v ∘ z.committed)
    (w ∘ z.committed) (fun _ h => of_decide_eq_true h)
  have H := eq.bind_left (after d z v a pay u)
  simp only [bind_map_left] at H
  rw [← sameAfter d z v a w b pay ok u]
  exact H

theorem changes (δ : Fin d.P → ℝ≥0∞)
    (ok : Agrees d z v a w b pay) (hide : d.c.PublicHiding)
    (sim : Simulates d pay δ)
    (left : ValidAt d z v a pay) (right : ValidAt d z w b pay) :
    distance (law d z v a) (law d z w b) ≤ Pays d pay δ + Pays d pay δ := by
  let : MeasurableSpace (Projection d) := ⊤
  obtain ⟨u,_⟩ := support_nonempty d.c.setup
  obtain ⟨pad,_⟩ := support_nonempty (d.c.coins u)
  let keep := equalSlots d z v w
  have stable := covered d z v a w b pay ok
  have H := sameHybrid d z v a w b pay ok hide pad
  refine (measureETVDist_triangle _ (hybrid d z v a pay keep pad) _).trans
    (add_le_add (near d z v a pay keep pad δ stable sim left) ?_)
  rw [measureETVDist_comm]
  exact (measureETVDist_congr EvalDistEq.rfl H).trans_le
    (near d z w b pay keep pad δ stable sim right)

theorem swap (k : Core d) (pk : d.PK) (s : d.A) (key : k.PK) (t : k.A)
    (δ : Fin d.P → ℝ≥0∞) (ok : Agrees d z v a w b pay)
    (hide : d.c.PublicHiding)
    (sim : Simulates d pay δ)
    (left : ValidAt d z v a pay) (right : ValidAt d z w b pay) :
    distance (view d <$> d.protocol.honest () (z,pk) (v,s,a))
      (view (install d k) <$> (install d k).protocol.honest () (z,key) (w,t,b)) ≤
        Pays d pay δ + Pays d pay δ := by
  let : MeasurableSpace (Projection d) := ⊤
  exact (measureETVDist_congr (baseLaw d z v a pk s) (nextLaw d z w b k key t)).trans_le
    (changes d z v a w b pay δ ok hide sim left right)

/-- Every input used by a predicate is fixed. Other committed
messages may change, and the two issuers may be unrelated. -/
theorem sameSelected (k : Core d) (pk : d.PK) (s : d.A) (key : k.PK) (t : k.A)
    (hide : d.c.PublicHiding)
    (same : ∀ j l, v (z.committed (z.pick j l)) = w (z.committed (z.pick j l))) :
    view d <$> d.protocol.honest () (z,pk) (v,s,a) =ᵈ
      view (install d k) <$> (install d k).protocol.honest () (z,key) (w,t,a) := by
  let : MeasurableSpace (Projection d) := ⊤
  have H := swap d z v a w a (fun _ => false) k pk s key t (fun _ => 0)
    (fun j _ => ⟨rfl,same j⟩) hide (fun _ h => by contradiction)
    (fun _ h => by contradiction) (fun _ h => by contradiction)
  simp only [Pays,ite_self,Finset.sum_const_zero,add_zero] at H
  have E := (measureETVDist_eq_zero_iff _ _).mp (le_antisymm H zero_le)
  intro p
  rw [prEvent_eq_evalDist_of_discrete,prEvent_eq_evalDist_of_discrete,E]

/-- A changed private input at one role requires only that role's
privacy guarantee, even if other roles share some of its positions. -/
theorem oneRole (k : Core d) (pk : d.PK) (s : d.A) (key : k.PK) (t : k.A)
    (hide : d.c.PublicHiding) (j : Fin d.P)
    (ok : ∀ h, h ≠ j → a h = b h ∧
      ∀ l, v (z.committed (z.pick h l)) = w (z.committed (z.pick h l)))
    (δ : ℝ≥0∞)
    (priv : (pluginSystems d.c d.phi d.plugins j).proof.Private δ)
    (left : Holds d z v a j) (right : Holds d z w b j) :
    distance (view d <$> d.protocol.honest () (z,pk) (v,s,a))
      (view (install d k) <$> (install d k).protocol.honest () (z,key) (w,t,b)) ≤
        δ + δ := by
  have H := swap d z v a w b (fun h => decide (h = j)) k pk s key t (fun _ => δ)
    (fun h h' => ok h (of_decide_eq_false h')) hide
    (fun h h' => (of_decide_eq_true h' : h = j).symm ▸ priv)
    (fun h h' => (of_decide_eq_true h' : h = j).symm ▸ left)
    (fun h h' => (of_decide_eq_true h' : h = j).symm ▸ right)
  simpa [Pays] using H

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared
