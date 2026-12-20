-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixFamily
import Socket.Credential.TypedRelayCore

/-! # One public comparison for every returned predicate opening -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Family

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Relay
variable (d : Description)
def fromPacket (o : Relay.Packet d) : Packet d :=
  (o.1.1,o.2.1,fun j => o.2.2 j.succ)

def conflicts (x : Stmt d) (w : Cred d) (r : Witness d) :
    List (OpeningPair d.F d.R) :=
  (List.finRange d.P).flatMap fun j =>
    ((List.finRange (d.width j)).map fun l =>
      let i := x.pick j l
      ((w.1 (x.committed i),w.2.2 i),(r j).1 l)).filter fun a => decide (a.1.1 ≠ a.2.1)

theorem occurrence (x : Stmt d) (w : Cred d) (r : Witness d) (a : OpeningPair d.F d.R) :
    a ∈ conflicts d x w r ↔ ∃ j l,
      ((w.1 (x.committed (x.pick j l)),w.2.2 (x.pick j l)),(r j).1 l) = a ∧ a.1.1 ≠ a.2.1 := by
  simp only [conflicts,List.mem_flatMap,List.mem_finRange,true_and,List.mem_filter,
    decide_eq_true_eq,List.mem_map,exists_and_right]

def result (w : Option (Cred d)) (r : Option (Witness d)) : PrefixView.Answer d :=
  w.bind fun a => r.map fun b => (a.1,a.2.1,fun j => (b j).2,a.2.2)

def report (x : Stmt d) (w : Option (Cred d)) (r : Option (Witness d)) :=
  w.bind fun a => r.bind fun b => (conflicts d x a b).head?

theorem compare (h : Params d) (o : Relay.Packet d) (w : Cred d) (r : Witness d)
    (auth : opened d h o w) (ok : reads d h.1 (fromPacket d o) r) :
    valid d h o (w.1,w.2.1,fun j => (r j).2,w.2.2) ∨
      Win d.c h.1 (report d o.1.1 (some w) (some r)) := by
  by_cases same : conflicts d o.1.1 w r = []
  · left
    refine ⟨⟨auth.1,auth.2.1,?_⟩,funext auth.2.2⟩
    intro j
    have eq : (w.1 ∘ o.1.1.committed ∘ o.1.1.pick j) =
        (fun l => ((r j).1 l).1) := by
      funext l
      by_contra clash
      have mem := (occurrence d o.1.1 w r
        ((w.1 (o.1.1.committed (o.1.1.pick j l)),w.2.2 (o.1.1.pick j l)),(r j).1 l)).mpr
          ⟨j,l,rfl,clash⟩
      rw [same] at mem
      contradiction
    simp only [bare,eq]
    exact (ok j).2
  · right
    let a := (conflicts d o.1.1 w r).head same
    have hit := List.head_mem same
    obtain ⟨j,l,eq,neq⟩ := (occurrence d o.1.1 w r a).mp hit
    refine ⟨a,?_,neq,?_⟩
    · exact List.head?_eq_some_head same
    · rw [← eq]
      exact (auth.2.2 (o.1.1.pick j l)).symm.trans ((ok j).1 l)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Family
