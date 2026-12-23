-- SPDX-License-Identifier: Apache-2.0
import Proofs.Composition.Readers
import Bridges.ExistingDefinitions.Closures

/-! Common evidence for the public and the prefix client. All estimates
here are per projection. The sum and the choice of readers are generic. -/

namespace Bridges.Finite
open OracleComp OracleSpec ENNReal MeasureTheory
open Socket.Credential Socket.Credential.Disclosure.Abstract
open Socket.Credential.Disclosure.Abstract.Selected
open Socket.Credential.Disclosure.Abstract.Selected.Side
open Socket.Credential.Disclosure.Abstract.Selected.Side.Modular
open Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed
open Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange
open Independent Issue Exchange.Relay
attribute [local instance] Description.msgEq Point.msgEq
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
noncomputable section

variable (d : Description) (rules : PrefixView.RulesAt d)
    (permit : Family.Permitted d) {T : Type} (q : d.point.Writer T)

local notation "m" => d.point.whole
local notation "wp" => (Composite.program q)

def games (j : d.point.Index) := game (d.point.component j) (pure ()) (rules j)

def reading : Spec.Reading (games d rules) (Bridges.binding d permit) where
  Tape := d.point.Coins T
  client := d.point.split q
  Run := Actual m wp
  sample r := actual m d.c wp (d.point.joined q r)
  failed z := Selected.accepts m wp z.1 ∧ ¬ succeeds m d.c wp z
  missed j z := Selected.missed m d.c wp j (Selected.project m wp j z)
  conflict z := Win d.c z.1.1 (Selected.report m wp z)
  report := d.point.report q

theorem aligned : (reading d rules permit q).Aligned := by
  refine ⟨fun z h => Selected.cover m d.c wp z h.1 h.2,?_,?_⟩
  · intro r j
    have H := (Side.transfer m d.c wp (d.point.adapter j)
      (Individual.Task.unpack (r j))).trans_eq
        (Individual.Task.local_error _ Prod.fst _ (d.point.methods j).task
          (d.point.methods j).setup (r j) (fun z => (d.point.methods j).proof.independent z.1))
    have L := (Side.projection m d.c wp (d.point.joined q r) j).prEvent_eq
      (Selected.missed m d.c wp j)
    rw [prEvent_map] at L
    exact L.trans_le H
  · intro r
    change _ = Pr{let z ← Session.Visible.showWith d.c.setup (d.point.report q r)}[Win d.c z.1 z.2]
    unfold Point.report
    erw [← Side.binding_eq m d.c wp (d.point.joined q r),prEvent_map]
    rfl

theorem retained (r : (reading d rules permit q).Readers) :
    (fun z => (z.1, sent wp z.1)) <$> actual m d.c wp (d.point.joined q r) =ᵈ
      (fun x => (x, sent wp x)) <$> Selected.original (Modular.ceremony d.point.methods) d.c wp :=
  Side.retained _ _ _ _

end
end Bridges.Finite
