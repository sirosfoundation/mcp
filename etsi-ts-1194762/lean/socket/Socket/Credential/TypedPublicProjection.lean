-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedPluginCost
import Socket.Credential.TypedPublicSampler

/-! # Effect of changing the issuer and public sampler on the predicate proofs

Remove the credential-specific proof, its local setup and the issuer
key. For a common request, the two simulated projections now differ
by exactly the distance of the two public commitment distributions.
No validity, hiding or simulator accuracy assumptions are needed. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq
open Issue
variable (d : Description) (z : Stmt d)

abbrev FrontView := d.U × Vector d
def fromFront (p : FrontView d) : ProbComp (Projection d) :=
  visible d p.1 p.2 (fake d z p.1 p.2)

local notation "sys" => system d.c d.verify d.phi d.core d.plugins
local notation "inst" => links d.c d.verify d.phi d.core d.plugins

private theorem omitHead {U G S₀ Y₀ : Type} {P N : ℕ} {S Y : Fin P → Type}
    (u : U) (v : Fin N → G)
    (k : ∀ i, ProbComp (Pack (Slots S₀ S) (Slots Y₀ Y) i)) :
    (fun y => (u,v,fun j : Fin P => y j.succ)) <$> packages k =ᵈ
      (fun y => (u,v,y)) <$> packages (Y := Pack S Y) (fun j => k j.succ) := by
  let Z := Pack (Slots S₀ S) (Slots Y₀ Y)
  have tail (a : Z 0) (b : ∀ i : Fin P, Z i.succ) :
      (fun j : Fin P => Fin.cons (α := Z) a b j.succ) = b :=
    funext fun j => Fin.cons_succ a b j
  simp only [packages,map_bind,Functor.map_map,tail]
  exact EvalDistEq.bind_const (k 0) _

theorem afterApply (pk : d.PK) (p : FrontView d) :
    view d <$> Composite.finish sys d.c inst z pk p =ᵈ fromFront d z p := by
  let s := Side.simulation sys d.c inst z
  let k := fun i => packet (s.params p.1 i)
    (fun a => s.prove p.1 pk i a (((sys).request z).publicInput i p.2))
  simp only [Composite.finish,finishSimulation,Functor.map_map]
  exact omitHead (S₀ := d.S₀) (Y₀ := d.Y₀) (S := d.S) (Y := d.Y) p.1 p.2 k

variable (g : PublicSampler.Law d) (pk : d.PK)

def projectedSampler :=
  view d <$> (PublicSampler.protocol d g).fake () (z,pk)

theorem afterSampler : projectedSampler d z g pk =ᵈ (g.output z pk >>= fromFront d z) := by
  refine ((Composite.finishLaw sys d.c inst d.dummy z pk g).map (view d)).trans ?_
  rw [map_bind]
  exact EvalDistEq.bind_right _ (afterApply d z pk)

def forget (t : Projection d) : FrontView d := (t.1,t.2.1)

theorem afterRead : forget d <$> projectedSampler d z g pk =ᵈ g.output z pk := by
  refine ((afterSampler d z g pk).map (forget d)).trans ?_
  rw [map_bind]
  refine EvalDistEq.trans ?_ (show (g.output z pk >>= pure) =ᵈ g.output z pk by rw [bind_pure])
  refine EvalDistEq.bind_right _ fun p => ?_
  simp only [fromFront,visible,map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def,forget]
  exact EvalDistEq.bind_const _ _

variable (k : Core d) (h : PublicSampler.Law (install d k)) (key : k.PK)

theorem afterSwap :
    distance (projectedSampler d z g pk) (projectedSampler (install d k) z h key) =
      distance (g.output z pk) (h.output z key) := by
  let : MeasurableSpace (Projection d) := ⊤
  let : MeasurableSpace (FrontView d) := ⊤
  apply le_antisymm
  · refine (measureETVDist_congr (afterSampler d z g pk)
      (afterSampler (install d k) z h key)).trans_le ?_
    exact Session.postprocess _ _ (fromFront d z)
  · refine (measureETVDist_congr (afterRead d z g pk).symm
      (afterRead (install d k) z h key).symm).trans_le ?_
    exact distance_map (forget d) _ _

theorem afterEqual :
    projectedSampler d z g pk =ᵈ projectedSampler (install d k) z h key ↔
      g.output z pk =ᵈ h.output z key := by
  constructor
  · intro E
    exact (afterRead d z g pk).symm.trans ((E.map (forget d)).trans
      (afterRead (install d k) z h key))
  · intro E
    refine (afterSampler d z g pk).trans ?_
    exact (E.bind_left (fromFront d z)).trans (afterSampler (install d k) z h key).symm

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared
