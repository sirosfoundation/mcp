-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedCoreTheorem

/-! # Projecting a chosen presentation to an earlier credential system

The old whole reader returns no openings. Its successful result alone
need not describe the committed values of the submitted packet. Here the
old authentication test, at a key chosen by the reduction, constrains
the messages read by the predicates. The replacement credential reader
supplies the new authentication and all the openings. The old reader
supplies the predicate witnesses.

The construction below is pointwise on arbitrary typed packets. It makes
no assertion of program eligibility or of a distributional bound. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Relay

open Independent OracleComp OracleSpec ENNReal
open Issue

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable (d : Description)

abbrev Packet := (Stmt d × d.PK) × Output d
abbrev Witness := Values d × d.A × Parameters d.Aux

/-- Opening and authentication requirements of the core alone. -/
def opened (h : Params d) (o : Packet d) (w : Cred d) : Prop :=
  credential d.c d.verify h.1 (coreInput o.1.1 o.1.2 o.2.1) w

def bare (w : PrefixView.Certificate d) : Witness d :=
  (w.1,w.2.1,w.2.2.1)

/-- Keep the coins in the actual return, also for the issuance interface. -/
def valid (h : Params d) (o : Packet d) (w : PrefixView.Certificate d) : Prop :=
  d.task.relation () o.1 (bare d w) ∧
    o.2.1 = d.c.vector h.1 (w.1 ∘ o.1.1.committed) w.2.2.2

variable (k : Core d)
local notation "new" => (install d k)

/-- A conversion on the core input only. It may use the result of the
replacement core reader. It has no argument for a predicate response
or a predicate witness. It must be total, even on failure. -/
abbrev Convert :=
  d.U → d.S₀ → k.S → Stmt d → k.PK → (Fin d.N → d.G) → k.Y →
    Option (Cred new) → d.PK × d.Y₀

/-- The conditional obligations concern the two core checks and the old
authentication relation. They say nothing about predicate knowledge.
Only the selected positions need be fixed by the translated key. -/
def Compatible (f : Convert d k) : Prop :=
  ∀ u s t x pk v π w,
    k.prove.check u t (coreInput x pk v) π →
    credential d.c k.verify u (coreInput x pk v) w →
    let b := f u s t x pk v π (some w)
    d.core.check u s (coreInput x b.1 v) b.2 ∧
      ∀ m a, d.verify b.1 m a → (∀ i ∈ x.disclosed, m i.1 = i.2) →
        ∀ j l, m (x.committed (x.pick j l)) = w.1 (x.committed (x.pick j l))

variable (f : Convert d k)

def previous (h : Params new) (s : d.S₀) : Params d :=
  (h.1,Fin.cons (α := Slots d.S₀ d.S) s (fun j => h.2 j.succ))

def project (h : Params new) (s : d.S₀) (o : Packet new) (r : Option (Cred new)) :
    Packet d :=
  let b := f h.1 s (h.2 0) o.1.1 o.1.2 o.2.1 (o.2.2 0) r
  ((o.1.1,b.1),o.2.1,Fin.cons (α := Slots d.Y₀ d.Y) b.2 (fun j => o.2.2 j.succ))

/-- No honesty or success hypothesis, even for the extraction result. -/
theorem retained (h : Params new) (s : d.S₀) (o : Packet new) (r : Option (Cred new)) :
    let old := project d k f h s o r
    old.1.1 = o.1.1 ∧ view d (previous d k h s,old.2) = view new (h,o.2) :=
  ⟨rfl,rfl⟩

theorem accepted (agree : Compatible d k f)
    (h : Params new) (s : d.S₀) (o : Packet new) (w : Cred new)
    (accept : (new).task.check () h o.1 o.2) (cd : opened new h o w) :
    let old := project d k f h s o (some w)
    d.task.check () (previous d k h s) old.1 old.2 :=
  ⟨(agree h.1 s (h.2 0) o.1.1 o.1.2 o.2.1 (o.2.2 0) w accept.1 cd).1,accept.2⟩

def assemble (r : Option (Cred new)) (y : Option (Witness d)) :
    PrefixView.Answer new :=
  r.bind fun w => y.map fun z => (w.1,w.2.1,z.2.2,w.2.2)

/-- The old vector is used only at the positions queried by the predicates.
The output vector, authentication and openings all come from the new reader. -/
theorem transport (agree : Compatible d k f)
    (h : Params new) (s : d.S₀) (o : Packet new) (w : Cred new) (y : Witness d)
    (accept : (new).task.check () h o.1 o.2) (cd : opened new h o w)
    (ok : d.task.relation () (project d k f h s o (some w)).1 y) :
    valid new h o (w.1,w.2.1,y.2.2,w.2.2) := by
  have eq := (agree h.1 s (h.2 0) o.1.1 o.1.2 o.2.1 (o.2.2 0) w accept.1 cd).2
    y.1 y.2.1 ok.1 ok.2.1
  refine ⟨⟨cd.1,cd.2.1,?_⟩,funext cd.2.2⟩
  intro j
  have E : y.1 ∘ o.1.1.committed ∘ o.1.1.pick j =
      w.1 ∘ o.1.1.committed ∘ o.1.1.pick j := funext (eq j)
  exact E ▸ (show d.phi j (o.1.1.committed ∘ o.1.1.pick j) (o.1.1.input j)
    (List.ofFn (y.1 ∘ o.1.1.committed ∘ o.1.1.pick j)) (y.2.2 j) from ok.2.2 j)

/-- Pointwise containment of failure events, including absent outputs. -/
theorem alternatives (agree : Compatible d k f)
    (h : Params new) (s : d.S₀) (o : Packet new) (r : Option (Cred new))
    (y : Option (Witness d)) (accept : (new).task.check () h o.1 o.2)
    (miss : ¬ ∃ w, assemble d k r y = some w ∧ valid new h o w) :
    let old := project d k f h s o r
    (k.prove.check h.1 (h.2 0) (coreInput o.1.1 o.1.2 o.2.1) (o.2.2 0) ∧
      ¬ ∃ w, r = some w ∧ opened new h o w) ∨
    (d.task.check () (previous d k h s) old.1 old.2 ∧
      ¬ ∃ z, y = some z ∧ d.task.relation () old.1 z) := by
  by_cases good : ∃ w, r = some w ∧ opened new h o w
  · obtain ⟨w,rfl,cd⟩ := good
    refine .inr ⟨accepted d k f agree h s o w accept cd,?_⟩
    rintro ⟨z,rfl,ok⟩
    exact miss ⟨_,rfl,transport d k f agree h s o w z accept cd ok⟩
  · exact .inl ⟨accept.1,good⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Relay
