-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedPrivacyReuse
import Socket.Credential.TypedStateExchange

/-! # Core substitution under existing whole-system privacy

The new credential has a local privacy proof. For the predicates
we retain their completeness and knowledge guarantees. For privacy
we reuse the earlier composite bound on all true comparison records.
The projected programs still require the new closure and binding
hypotheses. The actual issuer interaction may inspect every parameter. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq Point.msgEq
open Individual.BitTape (Class Knowledge Bits)
open Issue
structure SoundBits {U S X Y W : Type} (b : Method U S X Y W)
    (r : Class S (U × X) Y W) (ε : ℝ≥0∞) : Prop where
  complete : b.proof.Complete
  knowledge : Knowledge (b.task.single b.setup) r ε

variable (d : Description) (k : Core d)
    (a : CredentialClass d k) (t : PredicateClasses d)
    (α δ₀ : ℝ≥0∞) (ε : Fin d.P → ℝ≥0∞)
    (coreProof : BitLaws (coreSystem d.c k.verify k.prove) a α δ₀)
    (plugins : ∀ j, SoundBits (pluginSystems d.c d.phi d.plugins j) (t j) (ε j))
    (g : UniformBits.Gate (install d k))
    (scheme : Issue.Issuer (install d k)) (p : Issue.Wallet (install d k) scheme)
    (permitted : Composite.BindingProgram d.U d.F d.R → Prop)

local notation "new" => (install d k)
local notation "all" => (roles d k a t)
local notation "loss" => (Fin.cons (α := fun _ => ℝ≥0∞) α ε)
local notation "stat" => (α + ∑ j, ε j)

variable (β : ℝ≥0∞)
    (h : Raw.Codes (install d k).point) {l : ℕ}
    (w : Params (install d k) → Bits l → Issue.Visible (install d k) scheme p)
    (ok : ∀ j : (install d k).point.Index,
      Conditional.Given.Procedure d.U (Issue.Visible (install d k) scheme p)
        (install d k).point.S ((install d k).point.W j) → Prop)

local notation "sim" => (Conditional.Given.distribution w)
local notation "total" => (∑ j, Raw.cost (Description.point (install d k)) h j)

include coreProof plugins in
theorem soundAt (j : (new).point.Index) :
    SoundBits ((new).point.methods j) (all j) (loss j) := by
  cases j using Fin.cases with
  | zero => exact ⟨coreProof.complete,coreProof.knowledge⟩
  | succ i => exact plugins i

variable (joint : Raw.Closed (install d k).point h (roles d k a t)
      (UniformBits.internalGate (install d k) g) permitted)
    (issued : ByRole.StateClosed (install d k) scheme p (sampling d k h)
      w (roles d k a t) ok permitted)
    (secure : Composite.Secure d.c permitted β)
    (s : ℕ)
    (calls : ∀ pk u, IsQueryBoundP (p.before pk u) (fun z => z.isRight = true) s)

include coreProof plugins joint issued secure calls
theorem substituteCovered (η γ : ℝ≥0∞)
    (prior : d.protocol.Private γ) (covered : Shared.Transfer.Covered d k)
    (near : ByRole.stateCost new scheme p sim ≤ η) :
    (new).protocol.Complete ∧
    Knowledge (new).task g (stat + total + β) ∧
    (new).protocol.Private (δ₀ + γ) ∧
    ∃ e : PrefixView.Reader new scheme p,
      (Prod.fst <$> PrefixView.audit new scheme p e =ᵈ Issue.play new scheme p) ∧
      Issue.win new scheme p ≤ PrefixView.failure new scheme p e ∧
      PrefixView.failure new scheme p e ≤
        stat + total + β + η + Issue.advantage new scheme p (PrefixView.core new scheme p e) ∧
      ∀ pk, IsQueryBoundP (Issue.forger new scheme p (PrefixView.core new scheme p e) pk)
        (fun z => z.isRight = true) s := by
  have H := soundAt d k a t α δ₀ ε coreProof plugins
  have L : Raw.localGames (new).point all loss := fun j => (H j).knowledge
  have J := UniformBits.knowledge new g _
    (Raw.knowledge (new).point h all (UniformBits.internalGate new g) permitted loss β joint L secure)
  have C : (new).protocol.Complete :=
    perfect d.c k.verify d.phi k.prove d.plugins d.dummy
      (Composite.complete (new).point.whole d.c
        (installed (new).point.request d.c (new).point.methods (new).point.ports)
        d.dummy (fun j => (H j).complete))
  have P := Shared.Transfer.byCoverage d k δ₀ γ coreProof.privateView prior covered
  obtain ⟨E,_,same,sub,bound,caps⟩ :=
    ByRole.stateComposition new scheme p (sampling d k h) w all ok permitted
      loss β issued L secure s calls
  have A : (∑ j, loss j) = stat := Fin.sum_univ_succ loss
  erw [A] at J
  erw [A] at bound
  refine ⟨C,J,P,_,same,sub,bound.trans ?_,caps⟩
  have M := Finset.sum_le_sum (s := Finset.univ) (fun j _ => sample_cost d k h j)
  exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl M) le_rfl) near) le_rfl

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange
