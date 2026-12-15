-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedCoreExchange

/-! # The exact distribution of the predicates after omitting the credential

This projection retains the common setup, all commitments, and
all predicate proof parameters and responses. It is defined before
any acceptance tests. It needs no security hypothesis on either
credential mechanism. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq
open Issue
variable (d : Description) (z : Stmt d)

abbrev Local (j : Fin d.P) := Pack d.S d.Y j
abbrev Vector := Fin d.N → d.G
abbrev Tape := Fin d.N → d.R
abbrev Auxiliaries := Parameters d.Aux

variable (v : Values d) (a : Auxiliaries d)

def evidence (r : Tape d) (j : Fin d.P) : EvidenceAt d.F d.R (d.Aux j) (d.width j) :=
  ((fun l => (v (z.committed (z.pick j l)),r (z.pick j l))),a j)

def honest (u : d.U) (c : Vector d) (r : Tape d) (j : Fin d.P) : ProbComp (Local d j) :=
  (pluginSystems d.c d.phi d.plugins j).proof.honest u
    (predicateInput z j c) (evidence d z v a r j)

def fake (u : d.U) (c : Vector d) (j : Fin d.P) : ProbComp (Local d j) :=
  (pluginSystems d.c d.phi d.plugins j).proof.fake u (predicateInput z j c)

def visible (u : d.U) (c : Vector d) (x : ∀ j, ProbComp (Local d j)) :
    ProbComp (Projection d) :=
  (fun y => (u,c,y)) <$> packages (Y := Local d) x

def commitments (u : d.U) (r : Tape d) := d.c.vector u (v ∘ z.committed) r

def law : ProbComp (Projection d) := do
  let u ← d.c.setup
  let r ← d.c.tape d.N u
  let c := commitments d z v u r
  visible d u c (honest d z v a u c r)

theorem baseLaw (pk : d.PK) (s : d.A) :
    view d <$> d.protocol.honest () (z,pk) (v,s,a) =ᵈ law d z v a := by
  have H := Modular.projected
    (request (Context := d.Context) (N := d.N) d.verify d.phi) d.c (fun _ _ => True)
    (pluginSystems d.c d.phi d.plugins) (pluginPorts d.c d.verify d.phi d.plugins)
    (fun _ => d.verify) (fun q => q.context) (fun _ => trivial)
    (coreSystem d.c d.verify d.core) (corePort d.c d.verify d.phi d.core)
    z pk ⟨v,s,a⟩ s d.dummy
  unfold Description.protocol
  erw [honest_eq]
  simp only [portLaw,id_map] at H
  exact H

theorem nextLaw (k : Core d) (pk : k.PK) (s : k.A) :
    view (install d k) <$> (install d k).protocol.honest () (z,pk) (v,s,a) =ᵈ
      law d z v a :=
  baseLaw (install d k) z v a pk s

def Holds (j : Fin d.P) : Prop :=
  d.phi j (z.committed ∘ z.pick j) (z.input j)
    (List.ofFn (v ∘ z.committed ∘ z.pick j)) (a j)

theorem atRole (j : Fin d.P)
    (valid : Holds d z v a j) (u : d.U) (r : Tape d) (δ : ℝ≥0∞)
    (priv : (pluginSystems d.c d.phi d.plugins j).proof.Private δ) :
    distance
      (honest d z v a u (commitments d z v u r) r j)
      (fake d z u (commitments d z v u r) j) ≤ δ :=
  priv u (predicateInput z j (commitments d z v u r)) (evidence d z v a r j)
    ⟨fun _ => rfl,valid⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared
