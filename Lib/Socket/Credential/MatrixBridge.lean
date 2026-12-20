-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixTarget

/-! # Public conversion with an old reader that preserves openings -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Bridge

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Relay
variable (d : Description) (k : Core d)
local notation "D" => (install d k)

/-- A sufficient alternative to requiring the old key to determine all predicate inputs.
The converter sees the core input, proof and actual core read, never the issuer's secret. -/
def Accepts (f : Convert d k) : Prop :=
  ∀ u s t x pk v π w,
    k.prove.check u t (coreInput x pk v) π →
    credential d.c k.verify u (coreInput x pk v) w →
    let b := f u s t x pk v π (some w)
    d.core.check u s (coreInput x b.1 v) b.2

theorem ofCompatible (f : Convert d k) (h : Compatible d k f) : Accepts d k f :=
  fun _ _ _ _ _ _ _ _ a b => (h _ _ _ _ _ _ _ _ a b).1

def openings (x : Stmt d) (w : PrefixView.Certificate d) : Family.Witness D :=
  fun j => (fun l =>
    let i := x.pick j l
    (w.1 (x.committed i),w.2.2.2 i),w.2.2.1 j)

variable (f : Convert d k)
theorem retained (h : Params D) (s : d.S₀) (o : Relay.Packet D) (a : Cred D)
    (w : PrefixView.Certificate d)
    (good : valid d (previous d k h s) (Relay.project d k f h s o (some a)) w) :
    Family.reads D h.1 (Family.fromPacket D o) (openings d k o.1.1 w) := by
  intro j
  refine ⟨?_,good.1.2.2 j⟩
  intro l
  exact congrFun good.2 (o.1.1.pick j l)

def join (x : Stmt D) (a : Option (Cred D)) (w : PrefixView.Answer d) :=
  Family.result D a (w.map (openings d k x))
def detect (x : Stmt D) (a : Option (Cred D)) (w : PrefixView.Answer d) :=
  Family.report D x a (w.map (openings d k x))

theorem alternatives (translate : Accepts d k f) (h : Params D) (s : d.S₀)
    (o : Relay.Packet D) (a : Option (Cred D)) (w : PrefixView.Answer d)
    (pass : (D).task.check () h o.1 o.2)
    (miss : ¬ ∃ y, join d k o.1.1 a w = some y ∧ valid D h o y) :
    let b := Relay.project d k f h s o a
    (k.prove.check h.1 (h.2 0) (coreInput o.1.1 o.1.2 o.2.1) (o.2.2 0) ∧
      ¬ ∃ y, a = some y ∧ opened D h o y) ∨
    (d.task.check () (previous d k h s) b.1 b.2 ∧
      ¬ ∃ y, w = some y ∧ valid d (previous d k h s) b y) ∨
    Win d.c h.1 (detect d k o.1.1 a w) := by
  by_cases ha : ∃ y, a = some y ∧ opened D h o y
  · obtain ⟨y,rfl,good⟩ := ha
    by_cases hw : ∃ z, w = some z ∧ valid d (previous d k h s) (Relay.project d k f h s o (some y)) z
    · obtain ⟨z,rfl,ok⟩ := hw
      rcases Family.compare D h o y _ good (retained d k f h s o y z ok) with yes|win
      · exact (miss ⟨_,rfl,yes⟩).elim
      · exact Or.inr (Or.inr win)
    · exact Or.inr (Or.inl ⟨⟨translate h.1 s (h.2 0) o.1.1 o.1.2 o.2.1 (o.2.2 0) y
        pass.1 good,pass.2⟩,hw⟩)
  · exact Or.inl ⟨pass.1,ha⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Bridge
