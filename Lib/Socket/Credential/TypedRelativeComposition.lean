-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedRelativeRecovery
import Socket.Credential.TypedGeneratorPrefix

/-! # Joint recovery for issuance with public commitment parameters

The security properties refer to the unmodified local systems.
Only the projected clients, their admissible readers and the binding
program change. One common reconstruction fee covers all roles. The
ordinary generator-aware case pays zero. The signing challenger
receives exactly the projected pre-nonce signing program. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.Relative

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq Point.msgEq
variable (d : Description) (i : Issuer d) (p : Wallet d i)
variable (v : Plan d i p) (rules : PrefixView.RulesAt d)
    (permitted : Composite.BindingProgram d.U d.F d.R → Prop)

def admissible (r : Listeners d i p v) : Prop :=
  ∀ j, (rules j).reader _ (split d i p v j) (r j)

structure Closed : Prop where
  client : ∀ j, (rules j).prover _ (split d i p v j)
  binding : ∀ r, admissible d i p v rules r → permitted (report d i p v r)

variable (β : ℝ≥0∞) (s : ℕ)

theorem composition (ε : d.point.Index → ℝ≥0∞)
    (close : Closed d i p v rules permitted)
    (know : PrefixView.localGames d rules ε)
    (secure : Composite.Secure d.c permitted β)
    (cap : ∀ pk h, IsQueryBoundP (p.before pk h) (fun u => u.isRight = true) s) :
    ∃ r : Listeners d i p v,
      let e := joint d i p v r
      admissible d i p v rules r ∧
      (Prod.fst <$> PrefixView.audit d i p e =ᵈ play d i p) ∧
      win d i p ≤ PrefixView.failure d i p e ∧
      PrefixView.failure d i p e ≤
        (∑ j, ε j) + β + fee d i p v + advantage d i p (PrefixView.core d i p e) ∧
      ∀ pk, IsQueryBoundP (forger d i p (PrefixView.core d i p e) pk)
        (fun u => u.isRight = true) s := by
  choose r hr using (fun j => know j _ _ (close.client j))
  have ok : admissible d i p v rules r := fun j => (hr j).1
  refine ⟨r,ok,PrefixView.marginal d i p _,PrefixView.noRecord d i p _,?_,calls d i p _ s cap⟩
  refine (PrefixView.loss d i p _).trans (add_le_add ((error d i p v r).trans ?_) le_rfl)
  exact add_le_add (add_le_add (Finset.sum_le_sum (fun j _ => (hr j).2))
    (secure _ (close.binding r ok))) le_rfl

variable (b : Generators d i p) (a : PrefixView.CoreRules d) (u : RulesFor d)
local notation "cd" => (coreSystem d.c d.verify d.core)

theorem issuer (α : ℝ≥0∞) (η : Fin d.P → ℝ≥0∞)
    (close : Closed d i p (coinsAt d i p b) (combine a u) permitted)
    (auth : ((cd).task.single (cd).setup).Knowledge (pure ()) a α)
    (know : PredicateKnowledge d u η)
    (secure : Composite.Secure d.c permitted β)
    (cap : ∀ pk h, IsQueryBoundP (p.before pk h) (fun x => x.isRight = true) s) :
    ∃ e : PrefixView.Reader d i p,
      (Prod.fst <$> PrefixView.audit d i p e =ᵈ play d i p) ∧
      win d i p ≤ PrefixView.failure d i p e ∧
      PrefixView.failure d i p e ≤ α + (∑ j, η j) + β + advantage d i p (PrefixView.core d i p e) ∧
      ∀ pk, IsQueryBoundP (forger d i p (PrefixView.core d i p e) pk)
        (fun x => x.isRight = true) s := by
  obtain ⟨r,_,same,sub,bound,cost⟩ :=
    composition d i p (coinsAt d i p b) (combine a u) permitted β s _ close
      (PrefixView.games d a u α η auth know) secure cap
  refine ⟨_,same,sub,?_,cost⟩
  erw [Fin.sum_univ_succ (Fin.cons (α := fun _ => ℝ≥0∞) α η),
    generator_fee d i p b,add_zero] at bound
  exact bound

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.Relative
