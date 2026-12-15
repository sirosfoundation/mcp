-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedConditionalRecovery
import Socket.Credential.TypedIssueBits

/-! # Local knowledge on uniform bits with role-specific issuer simulations

This alternative allows a different issuer simulation per role.
The chosen projection receives the other proof parameters. It can
use a small table of possible continuations at its own coordinate.
The transfer hypothesis concerns this projected tape only. It can
recover the bits or realize the reader from the reconstructed state. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.ByRole

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq Point.msgEq
variable (d : Description) (i : Issuer d) (p : Wallet d i)

variable (v : Schedules d i p)
abbrev Codes := ∀ j : d.point.Index,
  Individual.BitTape.Code (Inputs d i p v j)

variable (k : Codes d i p v) (a : Raw.Roles d.point) (rules : PrefixView.RulesAt d)
    (permitted : Composite.BindingProgram d.U d.F d.R → Prop)

structure BitClosed (ζ : d.point.Index → ℝ≥0∞) : Prop where
  client : ∀ j, (a j).client _ (Individual.BitTape.run (split d i p v j) (k j))
  reader : ∀ j, Individual.BitTape.Transfer (split d i p v j) (k j) (a j)
    ((rules j).reader _ (split d i p v j)) (ζ j)
  binding : ∀ r, admissible d i p v r rules → permitted (binder d i p v r)

theorem bitComposition (ε ζ : d.point.Index → ℝ≥0∞) (β : ℝ≥0∞)
    (close : BitClosed d i p v k a rules permitted ζ)
    (know : Raw.localGames d.point a ε)
    (secure : Composite.Secure d.c permitted β)
    (s : ℕ)
    (cap : ∀ pk h, IsQueryBoundP (p.before pk h) (fun u => u.isRight = true) s) :
    ∃ r : Listeners d i p v,
      let e := joint d i p v r
      admissible d i p v r rules ∧
      (Prod.fst <$> PrefixView.audit d i p e =ᵈ play d i p) ∧
      win d i p ≤ PrefixView.failure d i p e ∧
      PrefixView.failure d i p e ≤
        (∑ j, ε j) + (∑ j, ζ j) + β + advantage d i p (PrefixView.core d i p e) ∧
      ∀ pk, IsQueryBoundP (forger d i p (PrefixView.core d i p e) pk)
        (fun u => u.isRight = true) s := by
  choose r hr using (fun j => Individual.BitTape.transfer (d.point.component j)
    (split d i p v j) (k j) (a j) ((rules j).reader _ (split d i p v j))
    (ε j) (ζ j) (know j) (close.client j) (close.reader j))
  have ok : admissible d i p v r rules := fun j => (hr j).1
  refine ⟨r,ok,PrefixView.marginal d i p _,PrefixView.noRecord d i p _,?_,calls d i p _ s cap⟩
  refine (PrefixView.loss d i p _).trans (add_le_add ((error d i p v r).trans ?_) le_rfl)
  rw [← Finset.sum_add_distrib]
  exact add_le_add (Finset.sum_le_sum (fun j _ => (hr j).2)) (secure _ (close.binding r ok))

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.ByRole
