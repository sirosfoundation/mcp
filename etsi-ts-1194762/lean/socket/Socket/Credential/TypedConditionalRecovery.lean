-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedConditionalMenu

/-! # Attribution after issuance using the whole proof setup

The projected adversary for each role first samples all other
public coordinates. It then samples its own conditional seed.
Every reader processes the same real issuer and wallet outcome.
The binding program runs the issuer once and compares all openings.
The forger forwards only the original issuance requests. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.ByRole

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq Point.msgEq
variable (d : Description) (i : Issuer d) (p : Wallet d i)

abbrev Schedules := ∀ j : d.point.Index, Plan d i p j

variable (v : Schedules d i p)
local notation "m" => d.point.whole
local notation "wp" => (Composite.program (writer d i p))
local notation "μ" => (draw d i p)

abbrev Inputs (j : d.point.Index) := Conditional.Tape μ j (v j)
abbrev Listeners := d.point.Readers (Inputs d i p v)

noncomputable def split : d.point.Writers (Inputs d i p v) :=
  fun j => Conditional.prover m d.c wp μ (v j) (d.point.adapter j)

variable (r : Listeners d i p v)

noncomputable def family : FamilyAt d i p :=
  fun j => Conditional.read m d.c wp μ (v j) (d.point.adapter j) (r j)

noncomputable def joint := reader d i p (family d i p v r)
noncomputable def binder := report d i p (family d i p v r)

theorem error :
    PrefixView.readerLoss d i p (joint d i p v r) ≤
      (∑ j, d.point.localLoss (split d i p v) r j) +
      d.point.breaks (binder d i p v r) := by
  refine aggregate d i p (family d i p v r) _ ?_
  intro j
  exact Conditional.transfer m d.c wp μ (v j) (d.point.adapter j) (r j)
    (d.point.methods j).setup (d.point.methods j).proof.independent

variable (rules : PrefixView.RulesAt d)
    (permitted : Composite.BindingProgram d.U d.F d.R → Prop)

def admissible : Prop := ∀ j, (rules j).reader _ (split d i p v j) (r j)

structure Closed : Prop where
  client : ∀ j, (rules j).prover _ (split d i p v j)
  binding : ∀ r, admissible d i p v r rules → permitted (binder d i p v r)

theorem composition (ε : d.point.Index → ℝ≥0∞) (β : ℝ≥0∞)
    (close : Closed d i p v rules permitted)
    (know : PrefixView.localGames d rules ε)
    (secure : Composite.Secure d.c permitted β)
    (s : ℕ)
    (cap : ∀ pk h, IsQueryBoundP (p.before pk h) (fun u => u.isRight = true) s) :
    ∃ r : Listeners d i p v,
      let e := joint d i p v r
      admissible d i p v r rules ∧
      (Prod.fst <$> PrefixView.audit d i p e =ᵈ play d i p) ∧
      win d i p ≤ PrefixView.failure d i p e ∧
      PrefixView.failure d i p e ≤
        (∑ j, ε j) + β + advantage d i p (PrefixView.core d i p e) ∧
      ∀ pk, IsQueryBoundP (forger d i p (PrefixView.core d i p e) pk)
        (fun u => u.isRight = true) s := by
  choose e he using (fun j => know j _ _ (close.client j))
  have ok : admissible d i p v e rules := fun j => (he j).1
  refine ⟨e,ok,PrefixView.marginal d i p _,PrefixView.noRecord d i p _,?_,calls d i p _ s cap⟩
  refine (PrefixView.loss d i p _).trans (add_le_add ((error d i p v e).trans ?_) le_rfl)
  exact add_le_add (Finset.sum_le_sum (fun j _ => (he j).2)) (secure _ (close.binding e ok))

def fromMenus (n : d.point.Index → ℕ)
    (a : ∀ j : d.point.Index, Menu d i p j (n j)) : Schedules d i p :=
  fun j => Menu.plan d i p j (a j)

noncomputable def finiteSetups (f : ∀ j, Fintype (d.point.S j)) : Schedules d i p :=
  fun j => letI := f j
           Menu.plan d i p j (finite d i p j)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.ByRole
