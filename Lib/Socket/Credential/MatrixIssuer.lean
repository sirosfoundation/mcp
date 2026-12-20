-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixJoin

/-! # One public-reader contract for presentation and live signing -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Join

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Relay
variable (d : Description)
abbrev Policy := ∀ T, Writer d T → Relay.Reader d T → Prop
def Certified (allow : Policy d) (ε : ℝ≥0∞) {T : Type} (q : Writer d T) :=
  ∃ e, allow T q e ∧ Relay.fee d q e ≤ ε

theorem knowledge {T : Type} (q : Writer d T) (allow : Policy d) (ε : ℝ≥0∞)
    (h : Certified d allow ε q) :
    ∃ e : Relay.Reader d T, allow T q e ∧
      ((fun z => (z.1,z.2.1,q.choose () z.1 z.2.1)) <$> Relay.audit d q e =ᵈ
        (do let s ← Issue.setup d
            let t ← q.coins
            pure (s,t,q.choose () s t))) ∧
      d.task.error (pure ()) q (Relay.forget d e) ≤ ε := by
  obtain ⟨e,good,bound⟩ := h
  exact ⟨e,good,Relay.marginal d q e,(Relay.forget_error d q e).trans bound⟩

variable (i : Issue.Issuer d) (p : Issue.Wallet d i)
def Logged (ε : ℝ≥0∞) (s : ℕ) (e : PrefixView.Reader d i p) : Prop :=
  (Prod.fst <$> PrefixView.audit d i p e =ᵈ Issue.play d i p) ∧
    PrefixView.readerLoss d i p e ≤ ε ∧
    Issue.win d i p ≤ PrefixView.failure d i p e ∧
    PrefixView.failure d i p e ≤ ε + Issue.advantage d i p (PrefixView.core d i p e) ∧
    ∀ pk, IsQueryBoundP (Issue.forger d i p (PrefixView.core d i p e) pk)
      (fun u => u.isRight = true) s

theorem issue (v : PrefixView.Exposure d i p) (allow : Policy d) (ε : ℝ≥0∞) (s : ℕ)
    (h : Certified d allow ε (PrefixView.client d i p v))
    (cap : ∀ pk h, IsQueryBoundP (p.before pk h) (fun u => u.isRight = true) s) :
    ∃ e : Relay.Reader d v.Seed, allow _ (PrefixView.client d i p v) e ∧
      Logged d i p ε s (PrefixView.reader d i p v e) := by
  obtain ⟨e,good,rate⟩ := h
  exact ⟨e,good,PrefixView.marginal d i p _,(Relay.Issued.readerLoss_eq d i p v e).trans_le rate,
    PrefixView.noRecord d i p _,(Relay.Issued.attribution d i p v e).trans
      (add_le_add rate le_rfl),Issue.calls d i p _ s cap⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Join
