-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedIssueBound

/-! # Ordinary predicate proofs suffice for issued credential attribution

In the predicate games the local prover sees its own setup parameter.
Its private tape includes samples of the remaining public parameters,
issuer and wallet. It has no external signing oracle. Each extractor
receives precisely this structured tape and the local public parameter. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq
variable (d : Description)
attribute [local instance] Point.msgEq
variable (i : Issuer d) (p : Wallet d i) (e : CoreReader d i p) (t : Tape d i p)
local notation "m" => d.point.whole
local notation "wp" => (wallet d i p t)
local notation "SideView" => (Base d i p t)
local notation "wr" => (writer d i p t)

abbrev Native (j : Fin d.P) := Individual.Extractor Unit
  (d.point.S j.succ) (d.point.Coins t.Seed j.succ) (d.point.W j.succ)

abbrev NativeReaders := ∀ j, Native d i p t j

variable (r : NativeReaders d i p t)

def toRemaining : Remaining d i p t := fun j =>
  Side.reader m d.c wp (d.point.adapter j.succ) (Individual.Task.unpack (r j))

noncomputable def localError (j : Fin d.P) :=
  (d.point.component j.succ).error (pure ()) (d.point.split wr j.succ) (r j)

theorem transferred (j : Fin d.P) :
    pluginLoss d i p t (toRemaining d i p t r) j ≤ localError d i p t r j :=
  (Side.transfer m d.c wp (d.point.adapter j.succ) (Individual.Task.unpack (r j))).trans_eq
    (Individual.Task.local_error _ Prod.fst _ (d.point.methods j.succ).task
      (d.point.methods j.succ).setup (r j) (fun z => (d.point.methods j.succ).proof.independent z.1))

def bindingClient : Composite.BindingProgram d.U d.F d.R :=
  Side.binding m wp (readers d i p e t (toRemaining d i p t r))

theorem ordinary :
    recoveryLoss d i p e ≤
      (cdLoss d i p e + ∑ j, localError d i p t r j) +
      (Pr{let z ← Session.Visible.showWith d.c.setup (bindingClient d i p e t r)}[Win d.c z.1 z.2]) + advantage d i p e :=
  (recovery d i p e t (toRemaining d i p t r)).trans
    (add_le_add (add_le_add (add_le_add le_rfl
      (Finset.sum_le_sum (fun j _ => transferred d i p t r j))) le_rfl) le_rfl)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue
