-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedPublicComposition
import Socket.Credential.PortableView

/-! # Replacing the credential in the explicit disclosure protocol

A new credential module supplies its types, verification equation
and local proof algorithms. The commitment law, statement types,
predicate systems and selection maps stay in place. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq
open Issue
variable (d : Description)

structure Core where
  PK : Type
  A : Type
  S : Type
  Y : Type
  verify : PK → (Fin d.L → d.F) → A → Prop
  prove : Algorithms d.U S (CoreStatement d.F d.G d.Context PK d.L d.N)
    Y (AuthWitness d.F A d.R d.L d.N)

variable (k : Core d)

def install : Description where
  F := d.F
  R := d.R
  U := d.U
  G := d.G
  Context := d.Context
  L := d.L
  P := d.P
  N := d.N
  width := d.width
  Public := d.Public
  Aux := d.Aux
  PK := k.PK
  A := k.A
  S₀ := k.S
  Y₀ := k.Y
  S := d.S
  Y := d.Y
  c := d.c
  dummy := d.dummy
  verify := k.verify
  phi := d.phi
  core := k.prove
  plugins := d.plugins

local notation "new" => (install d k)

theorem reissue (x : Stmt d) (pk : d.PK) (a : d.A) (v : Values d)
    (aux : Parameters d.Aux) (ok : d.task.relation () (x,pk) (v,a,aux))
    (key : k.PK) (auth : k.A) (signed : k.verify key v auth) :
    (new).task.relation () (x,key) (v,auth,aux) :=
  swap d.verify d.phi k.verify x pk v a aux ok key auth signed

theorem sameDecision (x : Stmt d) (u : d.U) (v : Fin d.N → d.G)
    (s : Parameters d.S) (y : Parameters d.Y)
    (pk : d.PK) (h : d.S₀) (c : d.Y₀)
    (key : k.PK) (b : k.S) (a : k.Y)
    (left : d.core.check u h (coreInput x pk v) c)
    (right : k.prove.check u b (coreInput x key v) a) :
    d.task.check () (u,Fin.cons (α := Slots d.S₀ d.S) h s) (x,pk)
      (v,Fin.cons (α := Slots d.Y₀ d.Y) c y) ↔
    (new).task.check () (u,Fin.cons (α := Slots k.S d.S) b s) (x,key)
      (v,Fin.cons (α := Slots k.Y d.Y) a y) := by
  constructor
  · intro l
    exact ⟨right,l.2⟩
  · intro r
    exact ⟨left,r.2⟩

abbrev Projection :=
  d.U × (Fin d.N → d.G) × (∀ i, Pack d.S d.Y i)

def view : Params d × Output d → Projection d :=
  Modular.visible (S₀ := d.S₀) (Y₀ := d.Y₀)

theorem unchanged (x : Stmt d) (pk : d.PK) (a : d.A)
    (key : k.PK) (auth : k.A) (v : Values d) (aux : Parameters d.Aux) :
    (view d <$> d.protocol.honest () (x,pk) (v,a,aux) =ᵈ
      view new <$> (new).protocol.honest () (x,key) (v,auth,aux)) ∧
    (view d <$> d.protocol.fake () (x,pk) =ᵈ
      view new <$> (new).protocol.fake () (x,key)) := by
  have H := Modular.invariant
    (request (Context := d.Context) (N := d.N) d.verify d.phi) d.c (fun _ _ => True)
    (pluginSystems d.c d.phi d.plugins) (pluginPorts d.c d.verify d.phi d.plugins)
    (fun _ => d.verify) (fun z => z.context) (fun _ => trivial)
    (coreSystem d.c d.verify d.core) (corePort d.c d.verify d.phi d.core)
    (fun _ => k.verify) (coreSystem d.c k.verify k.prove) (corePort d.c k.verify d.phi k.prove)
    x pk key ⟨v,a,aux⟩ a auth d.dummy
  unfold Description.protocol
  erw [honest_eq, honest_eq d.c k.verify d.phi k.prove d.plugins,
    simulated_eq, simulated_eq d.c k.verify d.phi k.prove d.plugins]
  exact H

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange
