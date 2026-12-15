-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedIssueGame

/-! # A private simulation tape for local predicate provers

The issuer and wallet prefix are simulated only to attack binding
and the individual predicate games. Their joint law is required at
the actual public parameters. No such tape is an input to the
authentication reader or the signature challenger. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq
variable (d : Description)

variable (i : Issuer d) (p : Wallet d i)

structure Tape where
  Seed : Type
  coins : ProbComp Seed
  produce : Params d → Seed → Prefix d i p × i.Nonce
  faithful : ∀ h, produce h <$> coins =ᵈ (do
    let y ← Issuance.startAt (signer d i) (policy d i) p.before h
    let n ← i.nonce
    pure (y,n))

variable (e : CoreReader d i p) (t : Tape d i p)
local notation "m" => d.point.whole

abbrev Base := d.U × Parameters (Slots d.S₀ d.S) × t.Seed

def reconstruct (v : Base d i p t) : Run d i p :=
  let h := (v.1,v.2.1)
  (h,t.produce h v.2.2)

def writer : d.point.Writer t.Seed where
  coins := t.coins
  choose _ h seed :=
    let z := reconstruct d i p t (h.1,h.2,seed)
    let o := sent d i p z
    ((o.1,key d i p z),o.2)

abbrev wallet := Composite.program (writer d i p t)

local notation "wp" => (wallet d i p t)
local notation "SideView" => (Base d i p t)

def cdRead : Side.ReadAt m wp 0 := fun h =>
  let z := reconstruct d i p t h
  Option.map ((d.point.adapter 0).decode (sent d i p z).1) <$> invoke d i p e z

def initial : ProbComp SideView :=
  Selected.original (ceremony d.point.methods) d.c wp

theorem setup_eq :
    setup d = (Composite.task m d.c).setup () :=
  (Typed.setup d.c d.verify d.phi d.core d.plugins d.dummy).symm

theorem law :
    reconstruct d i p t <$> initial d i p t =ᵈ play d i p := by
  let withSetup := fun h : Params d => Prod.mk h <$> t.produce h <$> t.coins
  have H : (setup d >>= withSetup) =ᵈ play d i p := by
    refine EvalDistEq.bind_right _ fun h => ?_
    have h' := (t.faithful h).map (Prod.mk h)
    simp only [map_bind,map_pure] at h'
    exact h'
  refine EvalDistEq.trans ?_ H
  erw [setup_eq d]
  simp only [initial,Selected.original,Composite.task,withSetup,
    map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def]
  erw [bind_assoc]
  refine EvalDistEq.bind_right d.c.setup fun u => ?_
  erw [bind_assoc (packages ((ceremony d.point.methods).params u))
    (fun s => pure (u,s))]
  refine EvalDistEq.bind_right (packages ((ceremony d.point.methods).params u)) fun s => ?_
  erw [pure_bind]
  rfl

theorem selected (h : SideView) :
    let z := reconstruct d i p t h
    let o := sent d i p z
    (Selected.sent wp h).index = o.1 ∧
    (Selected.sent wp h).issuer = key d i p z ∧
    (Selected.sent wp h).commitments = o.2.1 ∧
    (Selected.sent wp h).proofs = o.2.2 := ⟨rfl,rfl,rfl,rfl⟩

theorem checks (h : SideView) (good : accepts d i p (reconstruct d i p t h)) :
    Selected.accepts m wp h :=
  (Typed.verification d.c d.verify d.phi d.core d.plugins
    _ _ _ _).mpr good.2

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue
