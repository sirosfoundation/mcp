-- SPDX-License-Identifier: Apache-2.0
import Bridges.Composition.Reading

/-! The two uses of one occurrence-wise reading experiment. The public
answer forgets openings. The issuer audit keeps them on its real prefix. -/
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
    (permit : Family.Permitted d)
local notation "m" => d.point.whole
local notation "installed" => (links d.c d.verify d.phi d.core d.plugins)
local notation "readout" => (Typed.read d.c d.verify d.phi d.core d.plugins)
local notation "bindGame" => (Bridges.binding d permit)

section Public
variable (target : Exchange.PublicRules d)
local notation "external" => (game d.task (pure ()) target)
local notation "internalRules" => (internal d.c d.verify d.phi d.core d.plugins target)

def publicPath : Spec.PublicReading (games d rules) bindGame external where
  atClient _ q := reading d rules permit q
  output _ q r := readout (d.point.recover q r)

theorem publicSound (closed : Composite.Closed m d.c installed rules internalRules permit) :
    (publicPath d rules permit target).Sound := by
  intro T q hq
  have allowedReaders (r : (reading d rules permit q).Readers)
      (ok : (reading d rules permit q).Allowed r) :
      Admitted m d.c (Composite.program q) d.point.adapter
        (singleRules (k := Modular.ceremony d.point.methods) d.c rules)
        (fun j => Individual.Task.unpack (r j)) := by
    intro j
    change (rules j).reader _ (d.point.split q j)
      (Individual.Task.packed (Individual.Task.unpack (r j)))
    erw [Individual.Task.packed_unpack (r j)]
    exact ok j
  refine ⟨aligned d rules permit q,⟨closed.localClient T q hq,?_⟩,?_⟩
  · intro r hr
    exact closed.binds T q hq _ (allowedReaders r hr)
  · intro r hr
    refine ⟨closed.jointReader T q hq _ (allowedReaders r hr),?_⟩
    exact (Typed.miss d.c d.verify d.phi d.core d.plugins q (d.point.recover q r)).trans
      (Composite.extraction m d.c q (d.point.joined q r))
end Public

section Issued
variable (i : Issue.Issuer d) (w : Issue.Wallet d i) (v : PrefixView.Exposure d i w)
local notation "wr" => (PrefixView.client d i w v)

def issuedPath : Spec.IssuedReading (games d rules) bindGame (live d i w) where
  trial := reading d rules permit wr
  output := PrefixView.joint d i w v

theorem issuedSound (closed : PrefixView.Closed d i w v rules permit) :
    (issuedPath d rules permit i w v).Sound := by
  refine ⟨aligned d rules permit wr,⟨closed.client,closed.binding⟩,accounting d i w,?_⟩
  intro r
  change PrefixView.readerLoss d i w (PrefixView.joint d i w v r) ≤ _
  rw [PrefixView.readerLoss,← prEvent_map,(PrefixView.public_law d i w v r).prEvent_eq,prEvent_map]
  exact prEvent_mono _ _ _ (PrefixView.bad d i w v)
end Issued
end
end Bridges.Finite
