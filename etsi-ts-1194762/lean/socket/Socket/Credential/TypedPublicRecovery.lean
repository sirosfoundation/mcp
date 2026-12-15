-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedPublicPrefix

/-! # Constructing a joint reader from ordinary local readers

On the original visible input the reader reconstructs the projected
tape, obtains all individual witnesses and assembles one authentication
with openings and the auxiliary predicate witnesses. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.PrefixView

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq Point.msgEq
variable (d : Description) (i : Issuer d) (p : Wallet d i)

variable (v : Exposure d i p)
local notation "m" => d.point.whole
local notation "wr" => (client d i p v)
local notation "wp" => (Composite.program wr)
abbrev Listeners := d.point.Readers (d.point.Coins v.Seed)
variable (r : Listeners d i p v)
local notation "rr" => (d.point.joined wr r)

abbrev Transcript := d.U × Parameters (Slots d.S₀ d.S) × v.Seed
abbrev Joint := Actual m wp

def collect (x : Transcript d i p v) (res : Readings (active m wp x) d.R) :
    Answer d :=
  (Abstract.recover (active m wp x) res).map fun w =>
    (w.1.messages,w.1.credential,w.1.aux,w.2)

def program : Procedure d i p v :=
  fun h t =>
    let x := (h.1,h.2,t)
    collect d i p v x <$> packages (fun j => rr j x)

def joint := reader d i p v (program d i p v r)

def release (z : Joint d i p v) : PublicTrial d i p :=
  let h := (z.1.1,z.1.2.1)
  (h,v.showAt h z.1.2.2,collect d i p v z.1 z.2)

theorem public_law :
    publicPart d i p <$> audit d i p (joint d i p v r) =ᵈ
      release d i p v <$> actual m d.c wp rr := by
  refine (public_trial d i p v (program d i p v r)).trans ?_
  erw [simulated,setup_eq d]
  simp only [actual,Selected.original,Composite.task,program,release,
    map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def]
  erw [bind_assoc]
  refine EvalDistEq.bind_right d.c.setup fun u => ?_
  erw [bind_assoc (packages ((ceremony d.point.methods).params u))
    (fun s => pure (u,s))]
  refine EvalDistEq.bind_right (packages ((ceremony d.point.methods).params u)) fun s => ?_
  erw [pure_bind]

theorem bad (z : Joint d i p v) (h : miss d i p (release d i p v z)) :
    Selected.accepts m wp z.1 ∧ ¬ succeeds m d.c wp z := by
  refine ⟨(Typed.verification d.c d.verify d.phi d.core d.plugins
    _ _ _ _).mpr h.1,?_⟩
  rintro ⟨w,ρ,actualW,valid,opens,_⟩
  apply h.2
  refine ⟨(w.messages,w.credential,w.aux,ρ),?_,valid,opens⟩
  change collect d i p v z.1 z.2 = _
  erw [collect,actualW]
  rfl

noncomputable def readerLoss (e : Reader d i p) :=
  Pr{let z ← audit d i p e}[miss d i p (publicPart d i p z)]

theorem error :
    readerLoss d i p (joint d i p v r) ≤
      (∑ j, d.point.localLoss (d.point.split wr) r j) +
      d.point.breaks (d.point.report wr r) := by
  rw [readerLoss,← prEvent_map,(public_law d i p v r).prEvent_eq,prEvent_map]
  refine (prEvent_mono _ _ _ (bad d i p v)).trans
    (aggregate m d.c wp rr _ ?_)
  intro j
  exact (transfer m d.c wp (d.point.adapter j)
    (Individual.Task.unpack (r j))).trans_eq
      (Individual.Task.local_error _ Prod.fst _ (d.point.methods j).task
        (d.point.methods j).setup (r j) (fun z => (d.point.methods j).proof.independent z.1))

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.PrefixView
