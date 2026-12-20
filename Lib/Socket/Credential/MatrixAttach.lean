-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixAddition
import Socket.Credential.TypedRelayGame

/-! # Attach a local return to an actual certificate, including overlapping slots -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Exchange.Relay
variable (d : Description) (e : Extra d)
local notation "D" => (install d e)
abbrev Reading := EvidenceAt d.F d.R e.Aux e.width
def dropPacket (o : Exchange.Relay.Packet D) : Exchange.Relay.Packet d :=
  ((prior d e o.1.1,o.1.2),o.2.1,drop (S := d.Y) (A := e.Y) o.2.2)
def dropParams (h : Params D) : Params d := (h.1,drop (S := d.S) (A := e.S) h.2)

def extendAnswer (w : PrefixView.Certificate d) (r : Reading d e) :
    PrefixView.Certificate D :=
  (w.1,w.2.1,Fin.cons (α := Slots e.Aux d.Aux) r.2 w.2.2.1,w.2.2.2)

def addedClashes (x : Stmt D) (w : PrefixView.Certificate d) (r : Reading d e) :=
  ((List.finRange e.width).map fun l =>
    let i := x.pick (0 : Fin (d.P+1)) l
    ((w.1 (x.committed i),w.2.2.2 i),r.1 l)).filter fun a => decide (a.1.1 ≠ a.2.1)

theorem attach (h : Params D) (o : Exchange.Relay.Packet D) (w : PrefixView.Certificate d) (r : Reading d e)
    (old : valid d (dropParams d e h) (dropPacket d e o) w)
    (extra : (extraSystem d e).task.relation h.1
      (predicateInput o.1.1 (0 : Fin (d.P+1)) o.2.1) r) :
    valid D h o (extendAnswer d e w r) ∨
      Win d.c h.1 (addedClashes d e o.1.1 w r).head? := by
  let j : Fin (d.P+1) := 0
  let x := o.1.1
  by_cases same : addedClashes d e x w r = []
  · left
    refine ⟨⟨old.1.1,old.1.2.1,?_⟩,old.2⟩
    intro i
    change Fin (d.P+1) at i
    cases i using Fin.cases with
    | succ i => exact old.1.2.2 i
    | zero =>
      have eq : w.1 ∘ x.committed ∘ x.pick j = (fun l => (r.1 l).1) := by
        funext l
        by_contra clash
        let a := ((w.1 (x.committed (x.pick j l)),w.2.2.2 (x.pick j l)),r.1 l)
        have hit : a ∈ addedClashes d e x w r := by
          exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨l,List.mem_finRange _,rfl⟩,
            decide_eq_true clash⟩
        rw [same] at hit
        contradiction
      change e.test (x.committed ∘ x.pick j) (x.input j)
        (List.ofFn (w.1 ∘ x.committed ∘ x.pick j)) r.2
      rw [eq]
      exact extra.2
  · right
    let a := (addedClashes d e x w r).head same
    have mem : a ∈ addedClashes d e x w r := List.head_mem same
    obtain ⟨hmap,neq⟩ := List.mem_filter.mp mem
    obtain ⟨l,_,eq⟩ := List.mem_map.mp hmap
    refine ⟨a,List.head?_eq_some_head same,of_decide_eq_true neq,?_⟩
    rw [← eq]
    exact (congrFun old.2 (x.pick j l)).symm.trans (extra.1 l)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment
