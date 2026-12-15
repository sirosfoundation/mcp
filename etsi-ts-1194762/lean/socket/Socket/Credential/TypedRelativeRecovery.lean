-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedRelativeState

/-! # One reconstruction and the entire extracted witness

The extended commitment parameter is only part of the proof.
The live reader uses the real public commitment parameters, local
setups and the projected wallet state. The original signed vector,
its authentication, openings and the predicate witnesses are read
together. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.Relative

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq Point.msgEq
variable (d : Description) (i : Issuer d) (p : Wallet d i)
variable (v : Plan d i p)
local notation "D" => (enlarge d v.coins)
local notation "m" => (Point.whole (Description.point D))
local notation "wr" => (client d i p v)
local notation "wp" => (Composite.program wr)

abbrev Listeners := d.point.Readers ((D).point.Coins Unit)

variable (r : Listeners d i p v)
local notation "rr" => (Point.joined (Description.point D) wr r)

abbrev Transcript := (d.U × v.Seed) × Parameters (Slots d.S₀ d.S) × Unit
abbrev Joint := Actual m wp

def collect (x : Transcript d i p v) (res : Readings (active m wp x) d.R) :
    PrefixView.Answer d :=
  (Abstract.recover (active m wp x) res).map fun w =>
    (w.1.messages,w.1.credential,w.1.aux,w.2)

def program : Procedure d i p v :=
  fun h t =>
    let x := ((h.1,t),h.2,())
    collect d i p v x <$> packages (fun j => rr j x)

def joint := reader d i p v (program d i p v r)

def release (z : Joint d i p v) : PrefixView.PublicTrial d i p :=
  let h := (z.1.1.1,z.1.2.1)
  (h,v.showAt h z.1.1.2,collect d i p v z.1 z.2)

theorem bad (z : Joint d i p v) (h : PrefixView.miss d i p (release d i p v z)) :
    Selected.accepts m wp z.1 ∧ ¬ succeeds m (D).c wp z := by
  refine ⟨(Typed.verification (D).c (D).verify (D).phi (D).core (D).plugins
    (z.1.1,z.1.2.1) (Selected.sent wp z.1).index (Selected.sent wp z.1).issuer
    ((Selected.sent wp z.1).commitments,(Selected.sent wp z.1).proofs)).mpr h.1,?_⟩
  rintro ⟨w,ρ,actualW,valid,opens,_⟩
  apply h.2
  refine ⟨(w.messages,w.credential,w.aux,ρ),?_,valid,opens⟩
  change collect d i p v z.1 z.2 = _
  erw [collect,actualW]
  rfl

theorem reorder :
    (shadow d i p v >>= finish d i p v (program d i p v r)) =ᵈ
      release d i p v <$> actual m (D).c wp rr := by
  rw [shadow,setup_eq d]
  have start : (D).c.setup = packet d.c.setup v.coins := rfl
  have unit : (wp).coins = pure () := rfl
  unfold finish program
  simp only [actual,Selected.original,Composite.task,start,packet,unit,release,
    map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def]
  erw [bind_assoc,bind_assoc,bind_assoc,bind_assoc]
  refine EvalDistEq.bind_right d.c.setup fun u => ?_
  erw [bind_assoc (packages ((ceremony d.point.methods).params u))
    (fun s => pure (u,s))]
  let s := packages ((ceremony d.point.methods).params u)
  let k := fun (a : Parameters (Slots d.S₀ d.S)) (t : v.Seed) =>
    (program d i p v r (u,a) t >>= fun y => pure ((u,a),v.showAt (u,a) t,y))
  refine EvalDistEq.trans ?_ ((EvalDistEq.bind_bind_swap s (v.coins u) k).trans ?_)
  · refine EvalDistEq.bind_right s fun a => ?_
    erw [pure_bind,bind_assoc]
    refine EvalDistEq.bind_right (v.coins u) fun t => ?_
    erw [pure_bind]
    simp only [k,program,map_eq_bind_pure_comp,bind_assoc,Function.comp_def,pure_bind]
    rfl
  · erw [bind_assoc]
    refine EvalDistEq.bind_right (v.coins u) fun t => ?_
    erw [pure_bind,bind_assoc (packages ((ceremony (D).point.methods).params (u,t)))
      (fun a => pure ((u,t),a,()))]
    refine EvalDistEq.bind_right s fun a => ?_
    erw [pure_bind]
    simp only [k,program,map_eq_bind_pure_comp,bind_assoc,Function.comp_def,pure_bind]
    rfl

def split := strip d v.coins ((D).point.split wr)
def report := binding d v.coins ((D).point.report wr r)

theorem error :
    PrefixView.readerLoss d i p (joint d i p v r) ≤
      ((∑ j, d.point.localLoss (split d i p v) r j) +
      d.point.breaks (report d i p v r)) + fee d i p v := by
  refine (reader_fee d i p v (program d i p v r)).trans (add_le_add ?_ le_rfl)
  rw [(reorder d i p v r).prEvent_eq,prEvent_map]
  refine (prEvent_mono _ _ _ (bad d i p v)).trans ?_
  unfold report
  erw [← binding_eq d v.coins ((D).point.report wr r)]
  refine aggregate m (D).c wp rr _ ?_
  intro j
  refine (transfer m (D).c wp ((D).point.adapter j)
    (Individual.Task.unpack (r j))).trans_eq ?_
  refine Eq.trans (Individual.Task.local_error _ Prod.fst _ ((D).point.methods j).task
    ((D).point.methods j).setup (r j) (fun z => ((D).point.methods j).proof.independent z.1)) ?_
  exact local_eq d v.coins ((D).point.split wr) r j

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.Relative
