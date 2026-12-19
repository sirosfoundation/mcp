-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedAcceptedProjection

/-! # Predicate evidence before authentication -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Family

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

variable (d : Description)

abbrev Packet := Stmt d × (Fin d.N → d.G) × Parameters d.Y
abbrev Witness := ∀ j, EvidenceAt d.F d.R (d.Aux j) (d.width j)

def checks (u : d.U) (s : Parameters d.S) (p : Packet d) : Prop :=
  ∀ j, (d.plugins j).check u (s j) (predicateInput p.1 j p.2.1) (p.2.2 j)

def reads (u : d.U) (p : Packet d) (r : Witness d) : Prop :=
  ∀ j, predicate d.c d.phi j u (predicateInput p.1 j p.2.1) (r j)

variable (k : Core d)
local notation "Nw" => (install d k)

/-- The predicate game sees the retained methods and public inputs alone. -/
theorem invariant (u : d.U) (s : Parameters d.S) (p : Packet d) (r : Witness d) :
    (checks Nw u s p ↔ checks d u s p) ∧ (reads Nw u p r ↔ reads d u p r) :=
  ⟨Iff.rfl, Iff.rfl⟩

theorem split (u : d.U) (s : Parameters d.S) (p : Packet d) (key : k.PK)
    (t : k.S) (y : k.Y) :
    (Nw).task.check () (u,Fin.cons (α := Slots k.S d.S) t s) (p.1,key)
      (p.2.1,Fin.cons (α := Slots k.Y d.Y) y p.2.2) ↔
    k.prove.check u t (coreInput p.1 key p.2.1) y ∧ checks d u s p := Iff.rfl

theorem aligned (u : d.U) (p : Packet d) (r : Witness d) (key : k.PK)
    (w : AuthWitness d.F k.A d.R d.L d.N)
    (auth : credential d.c k.verify u (coreInput p.1 key p.2.1) w)
    (good : reads d u p r)
    (same : ∀ j l, ((r j).1 l).1 = w.1 (p.1.committed (p.1.pick j l))) :
    (Nw).task.relation () (p.1,key) (w.1,w.2.1,fun j => (r j).2) := by
  refine ⟨auth.1,auth.2.1,?_⟩
  intro j
  have E : (fun l => ((r j).1 l).1) = w.1 ∘ p.1.committed ∘ p.1.pick j :=
    funext (same j)
  exact E ▸ (show d.phi j (p.1.committed ∘ p.1.pick j) (p.1.input j)
    (List.ofFn (fun l => ((r j).1 l).1)) (r j).2 from (good j).2)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Family
