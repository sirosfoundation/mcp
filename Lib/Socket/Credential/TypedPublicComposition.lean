-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedPublicAttribution
import Socket.Credential.TypedPublicRecovery

/-! # Ordinary local provers and public extraction after actual issuance

No component extractor is handed signing access. The prefix view is
sampled from the true issuer law inside each local prover. The result
uses the structured visible tape and assumes the program class admits
the indicated projections and binding client. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.PrefixView

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq Point.msgEq
variable (d : Description) (i : Issuer d) (p : Wallet d i)

variable (v : Exposure d i p)
local notation "m" => d.point.whole
local notation "wr" => (client d i p v)
local notation "wp" => (Composite.program wr)

abbrev RulesAt := ∀ j : d.point.Index,
  Rules d.point.U (d.point.S j) (d.point.X j) (d.point.Y j) (d.point.W j)

variable (rules : RulesAt d)

def admissible (r : Listeners d i p v) : Prop :=
  ∀ j, (rules j).reader _ (d.point.split wr j) (r j)

variable (permitted : Composite.BindingProgram d.U d.F d.R → Prop)

structure Closed : Prop where
  client : ∀ j, (rules j).prover _ (d.point.split wr j)
  binding : ∀ r, admissible d i p v rules r → permitted (d.point.report wr r)

variable (ε : d.point.Index → ℝ≥0∞) (β : ℝ≥0∞)

def localGames : Prop :=
  ∀ j, (d.point.component j).Knowledge (pure ()) (rules j) (ε j)

/-- Actual public recovery conditioned only on local knowledge
and binding. The credential forgery term is the success probability
of the explicit derived issuer client. -/
theorem composition
    (close : Closed d i p v rules permitted)
    (know : localGames d rules ε)
    (secure : Composite.Secure d.c permitted β)
    (s : ℕ)
    (cap : ∀ pk h, IsQueryBoundP (p.before pk h) (fun u => u.isRight = true) s) :
    ∃ r : Listeners d i p v,
      let e := joint d i p v r
      admissible d i p v rules r ∧
      (Prod.fst <$> audit d i p e =ᵈ play d i p) ∧
      win d i p ≤ failure d i p e ∧
      failure d i p e ≤ (∑ j, ε j) + β + advantage d i p (core d i p e) ∧
      ∀ pk, IsQueryBoundP (forger d i p (core d i p e) pk)
        (fun u => u.isRight = true) s := by
  choose r hr using (fun j => know j _ _ (close.client j))
  have ok : admissible d i p v rules r := fun j => (hr j).1
  refine ⟨r,ok,marginal d i p _,noRecord d i p _,?_,calls d i p _ s cap⟩
  refine (loss d i p _).trans (add_le_add ((error d i p v r).trans ?_) le_rfl)
  exact add_le_add (Finset.sum_le_sum (fun j _ => (hr j).2))
    (secure _ (close.binding r ok))

/-- One security game for committed disclosure, one for each plugin.
The public statement index and authenticated message positions are
chosen by the wallet after the honest verifier's nonce. -/
abbrev CoreRules :=
  Rules d.U d.S₀ (CoreStatement d.F d.G d.Context d.PK d.L d.N) d.Y₀ (Cred d)

variable (a : CoreRules d) (u : RulesFor d)
local notation "rulesAll" => (Modular.combine a u)
local notation "cd" => (coreSystem d.c d.verify d.core)

theorem games (α : ℝ≥0∞) (η : Fin d.P → ℝ≥0∞)
    (auth : ((cd).task.single (cd).setup).Knowledge (pure ()) a α)
    (know : PredicateKnowledge d u η) :
    localGames d rulesAll (Fin.cons (α := fun _ => ℝ≥0∞) α η) := by
  intro j
  cases j using Fin.cases with
  | zero => exact auth
  | succ j => exact know j

/-- For an issuance phase independent of proof setup, all local
games have ordinary private tapes. Only the public part of the prefix
is retained by their prover. -/
theorem ordinary (b : Early d i p) (α : ℝ≥0∞) (η : Fin d.P → ℝ≥0∞)
    (close : Closed d i p (early d i p b) rulesAll permitted)
    (auth : ((cd).task.single (cd).setup).Knowledge (pure ()) a α)
    (know : PredicateKnowledge d u η)
    (secure : Composite.Secure d.c permitted β)
    (s : ℕ)
    (cap : ∀ pk h, IsQueryBoundP (p.before pk h) (fun x => x.isRight = true) s) :
    ∃ e : Reader d i p,
      (Prod.fst <$> audit d i p e =ᵈ play d i p) ∧
      win d i p ≤ failure d i p e ∧
      failure d i p e ≤ α + (∑ j, η j) + β + advantage d i p (core d i p e) ∧
      ∀ pk, IsQueryBoundP (forger d i p (core d i p e) pk)
        (fun x => x.isRight = true) s := by
  obtain ⟨r,_,same,sub,bound,cost⟩ :=
    composition d i p (early d i p b) rulesAll permitted _ β close
      (games d a u α η auth know) secure s cap
  refine ⟨_,same,sub,?_,cost⟩
  erw [Fin.sum_univ_succ (Fin.cons (α := fun _ => ℝ≥0∞) α η)] at bound
  exact bound

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.PrefixView
