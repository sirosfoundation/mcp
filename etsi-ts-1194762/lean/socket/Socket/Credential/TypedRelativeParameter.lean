-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedPublicComposition

/-! # Sampling an auxiliary state after commitment parameters

The auxiliary value is internal to the projected programs. A local
proof verifier is still the original verifier under the original
parameters. Removing the extra coordinate preserves the local
knowledge error exactly. The binding client generates this extra
coordinate internally and uses the original commitment parameters. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.Relative

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq Point.msgEq
open Individual

def attach {U S X Y W V : Type} (a : Algorithms U S X Y W) :
    Algorithms (U × V) S X Y W where
  setup := a.setup
  check x := a.check x.1
  prove s x := a.prove s x.1
  simulated := a.simulated
  simulate s x := a.simulate s x.1

variable (d : Description) {V : Type} (draw : d.U → ProbComp V)

def enlarge : Description where
  F := d.F
  R := d.R
  U := d.U × V
  G := d.G
  Context := d.Context
  L := d.L
  P := d.P
  N := d.N
  width := d.width
  Public := d.Public
  Aux := d.Aux
  PK := d.PK
  A := d.A
  S₀ := d.S₀
  Y₀ := d.Y₀
  S := d.S
  Y := d.Y
  c := ⟨packet d.c.setup draw,fun x => d.c.coins x.1,
     fun x => d.c.apply x.1,fun x => d.c.dummy x.1⟩
  dummy := d.dummy
  verify := d.verify
  phi := d.phi
  core := attach d.core
  plugins j := attach (d.plugins j)

local notation "D" => (enlarge d draw)

variable {T : d.point.Index → Type}
    (b : (enlarge d draw).point.Writers T)
    (r : d.point.Readers T)

def strip : d.point.Writers T := fun j =>
  { coins := (b j).coins
    choose := fun _ h t =>
      let o := (b j).choose () h t
      ((o.1.1.1,o.1.2),o.2) }

theorem local_eq (j : d.point.Index) :
    (D).point.localLoss b r j = d.point.localLoss (strip d draw b) r j := by
  cases j using Fin.cases with
  | zero => rfl
  | succ j => rfl

variable (g : Composite.BindingProgram (d.U × V) d.F d.R)

def binding : Composite.BindingProgram d.U d.F d.R := fun u => do
  let v ← draw u
  g (u,v)

theorem binding_eq : (D).point.breaks g = d.point.breaks (binding d draw g) := by
  change Pr{let z ← Session.Visible.showWith (packet d.c.setup draw) g}[Win d.c z.1.1 z.2] =
    Pr{let z ← Session.Visible.showWith d.c.setup (binding d draw g)}[Win d.c z.1 z.2]
  simp only [Session.Visible.showWith,binding,packet,map_eq_bind_pure_comp,
    bind_assoc,pure_bind,Function.comp_def]

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.Relative
