-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedBitExchange
import Socket.Credential.TypedStateBits

/-! # A credential swap with one approximation for setup-dependent issuance

The local bit games are the same in both reductions. The additional
assumption is a state-based implementation of their readers on the
particular projected issuance programs. The real signing interaction
may inspect all public parameters. Its simulation is used only inside
the reductions and is charged once. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq Point.msgEq
open Individual.BitTape (Class Knowledge Bits)
open Issue
variable (d : Description) (k : Core d)
    (a : CredentialClass d k) (t : PredicateClasses d)
    (α δ₀ : ℝ≥0∞) (ε δ : Fin d.P → ℝ≥0∞)
    (coreProof : BitLaws (coreSystem d.c k.verify k.prove) a α δ₀)
    (plugins : ∀ j, BitLaws (pluginSystems d.c d.phi d.plugins j) (t j) (ε j) (δ j))
    (g : UniformBits.Gate (install d k))
    (scheme : Issue.Issuer (install d k)) (p : Issue.Wallet (install d k) scheme)
    (permitted : Composite.BindingProgram d.U d.F d.R → Prop)

local notation "new" => (install d k)
local notation "all" => (roles d k a t)
local notation "loss" => (Fin.cons (α := fun _ => ℝ≥0∞) α ε)
local notation "cost" => (Fin.cons (α := fun _ => ℝ≥0∞) δ₀ δ)
local notation "stat" => (α + ∑ j, ε j)

variable (β : ℝ≥0∞)
    (h : Raw.Codes (install d k).point) {l : ℕ}
    (w : Params (install d k) → Bits l → Issue.Visible (install d k) scheme p)
    (ok : ∀ j : (install d k).point.Index,
      Conditional.Given.Procedure d.U (Issue.Visible (install d k) scheme p)
        (install d k).point.S ((install d k).point.W j) → Prop)

def sampling : ByRole.Draws new where
  length j := (h j).length
  publicParams j := (h j).encode

local notation "sim" => (Conditional.Given.distribution w)
local notation "total" => (∑ j, Raw.cost (Description.point (install d k)) h j)

theorem sample_cost (j : (new).point.Index) :
    ByRole.publicError new (sampling d k h) j ≤ Raw.cost (new).point h j :=
  Individual.BitTape.sample_le (h j) (Raw.rest (new).point j)

variable (joint : Raw.Closed (install d k).point h (roles d k a t)
      (UniformBits.internalGate (install d k) g) permitted)
    (issued : ByRole.StateClosed (install d k) scheme p (sampling d k h)
      w (roles d k a t) ok permitted)
    (hide : d.c.PublicHiding)
    (secure : Composite.Secure d.c permitted β)
    (s : ℕ)
    (calls : ∀ pk u, IsQueryBoundP (p.before pk u) (fun z => z.isRight = true) s)

include coreProof plugins joint issued hide secure calls
theorem substituteState (η : ℝ≥0∞)
    (near : ByRole.stateCost new scheme p sim ≤ η) :
    (new).protocol.Complete ∧
    Knowledge (new).task g (stat + total + β) ∧
    (new).protocol.Private (δ₀ + ∑ j, δ j) ∧
    ∃ e : PrefixView.Reader new scheme p,
      (Prod.fst <$> PrefixView.audit new scheme p e =ᵈ Issue.play new scheme p) ∧
      Issue.win new scheme p ≤ PrefixView.failure new scheme p e ∧
      PrefixView.failure new scheme p e ≤
        stat + total + β + η + Issue.advantage new scheme p (PrefixView.core new scheme p e) ∧
      ∀ pk, IsQueryBoundP (Issue.forger new scheme p (PrefixView.core new scheme p e) pk)
        (fun z => z.isRight = true) s := by
  have H := lawsAt d k a t α δ₀ ε δ coreProof plugins
  have L : Raw.localGames (new).point all loss := fun j => (H j).knowledge
  have J := UniformBits.composition new g h all permitted loss cost β joint L
    secure hide (fun j => (H j).complete) (fun j => (H j).privateView)
  obtain ⟨E,_,same,sub,bound,caps⟩ :=
    ByRole.stateComposition new scheme p (sampling d k h) w all ok permitted
      loss β issued L secure s calls
  have A : (∑ j, loss j) = stat := Fin.sum_univ_succ loss
  have B : (∑ j, cost j) = δ₀ + ∑ j, δ j := Fin.sum_univ_succ cost
  erw [A,B] at J
  erw [A] at bound
  refine ⟨J.1,J.2.1,J.2.2,_,same,sub,bound.trans ?_,caps⟩
  have M := Finset.sum_le_sum (s := Finset.univ) (fun j _ => sample_cost d k h j)
  exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl M) le_rfl) near) le_rfl

/-- Exact sampling and exact transfer of public setup bits. The
local reader here uses the wallet state, not the issuer's hidden
coins. This assumption is separate from knowing its query count. -/
theorem substituteExact
    (seeds : ∀ j, Raw.cost (new).point h j = 0)
    (faithful : ∀ z, ByRole.draw new scheme p z =ᵈ sim z) :
    (new).protocol.Complete ∧
    Knowledge (new).task g (stat + β) ∧
    (new).protocol.Private (δ₀ + ∑ j, δ j) ∧
    ∃ e : PrefixView.Reader new scheme p,
      (Prod.fst <$> PrefixView.audit new scheme p e =ᵈ Issue.play new scheme p) ∧
      Issue.win new scheme p ≤ PrefixView.failure new scheme p e ∧
      PrefixView.failure new scheme p e ≤
        stat + β + Issue.advantage new scheme p (PrefixView.core new scheme p e) ∧
      ∀ pk, IsQueryBoundP (Issue.forger new scheme p (PrefixView.core new scheme p e) pk)
        (fun z => z.isRight = true) s := by
  have same : ByRole.stateCost new scheme p sim ≤ 0 := by
    refine ByRole.conditional_bound _ _ _ _ 0 ?_
    intro z
    let : MeasurableSpace (Issue.Visible new scheme p) := ⊤
    exact le_of_eq ((measureETVDist_eq_zero_iff _ _).mpr (faithful z).evalDist_eq)
  have H := substituteState d k a t α δ₀ ε δ coreProof plugins g scheme p permitted β
    h w ok joint issued hide secure s calls 0 same
  have E : total = 0 := Finset.sum_eq_zero (fun j _ => seeds j)
  erw [E,add_zero,add_zero] at H
  exact H

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange
