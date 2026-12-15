-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedIssueBits
import Socket.Credential.TypedCoreExchange
import Socket.Credential.TypedBitComposition

/-! # Replacing a credential using the same uniform-bit local assumptions

The local laws for the existing predicates are independent of the
issuer. A single set of local laws suffices for both presentations
and actual issuance. The two reductions have different tape laws,
so the statement gives them separate admissibility and cost terms. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq Point.msgEq
open Individual.BitTape (Class Knowledge)
open Issue

structure BitLaws {U S X Y W : Type} (a : Method U S X Y W)
    (r : Class S (U × X) Y W) (ε δ : ℝ≥0∞) : Prop where
  complete : a.proof.Complete
  knowledge : Knowledge (a.task.single a.setup) r ε
  privateView : a.proof.Private δ

variable (d : Description) (k : Core d)
local notation "new" => (install d k)

abbrev CredentialClass :=
  Class k.S (d.U × CoreStatement d.F d.G d.Context k.PK d.L d.N)
    k.Y (AuthWitness d.F k.A d.R d.L d.N)
abbrev PredicateClasses := ∀ j : Fin d.P, Class (d.S j)
  (d.U × PredicateStatement d.G d.Context (d.Public j) d.L d.N (d.width j))
  (d.Y j) (EvidenceAt d.F d.R (d.Aux j) (d.width j))

variable (a : CredentialClass d k) (t : PredicateClasses d)

def roles : Raw.Roles (new).point :=
  Fin.cases (motive := fun i =>
    Class ((new).point.S i) (d.U × (new).point.X i)
      ((new).point.Y i) ((new).point.W i)) a t

variable (α δ₀ : ℝ≥0∞) (ε δ : Fin d.P → ℝ≥0∞)
    (coreProof : BitLaws (coreSystem d.c k.verify k.prove) a α δ₀)
    (plugins : ∀ j, BitLaws (pluginSystems d.c d.phi d.plugins j) (t j) (ε j) (δ j))

local notation "loss" => (Fin.cons (α := fun _ => ℝ≥0∞) α ε)
local notation "cost" => (Fin.cons (α := fun _ => ℝ≥0∞) δ₀ δ)

include coreProof plugins in
theorem lawsAt (j : (new).point.Index) :
    BitLaws ((new).point.methods j) (roles d k a t j) (loss j) (cost j) := by
  cases j using Fin.cases with
  | zero => exact coreProof
  | succ i => exact plugins i

variable (g : UniformBits.Gate (install d k))
    (scheme : Issue.Issuer (install d k)) (p : Issue.Wallet (install d k) scheme)
    (b : Relative.Generators (install d k) scheme p)
    (permitted : Composite.BindingProgram d.U d.F d.R → Prop)

local notation "all" => (roles d k a t)
local notation "pref" => (Relative.coinsAt new scheme p b)

include coreProof plugins in
theorem substituteBits (β : ℝ≥0∞)
    (h : Raw.Codes (new).point)
    (c : Relative.Codes new scheme p pref)
    (rules : PrefixView.RulesAt new)
    (ζ : (new).point.Index → ℝ≥0∞)
    (joint : Raw.Closed (new).point h all (UniformBits.internalGate new g) permitted)
    (issued : Relative.BitClosed new scheme p pref c all rules permitted ζ)
    (hide : d.c.PublicHiding)
    (secure : Composite.Secure d.c permitted β)
    (s : ℕ)
    (calls : ∀ pk u, IsQueryBoundP (p.before pk u) (fun z => z.isRight = true) s) :
    (new).protocol.Complete ∧
    Knowledge (new).task g (α + (∑ j, ε j) + (∑ j, Raw.cost (new).point h j) + β) ∧
    (new).protocol.Private (δ₀ + ∑ j, δ j) ∧
    ∃ e : PrefixView.Reader new scheme p,
      (Prod.fst <$> PrefixView.audit new scheme p e =ᵈ Issue.play new scheme p) ∧
      Issue.win new scheme p ≤ PrefixView.failure new scheme p e ∧
      PrefixView.failure new scheme p e ≤
        α + (∑ j, ε j) + (∑ j, ζ j) + β +
          Issue.advantage new scheme p (PrefixView.core new scheme p e) ∧
      ∀ pk, IsQueryBoundP (Issue.forger new scheme p (PrefixView.core new scheme p e) pk)
        (fun z => z.isRight = true) s := by
  have H := lawsAt d k a t α δ₀ ε δ coreProof plugins
  have L : Raw.localGames (new).point all loss := fun j => (H j).knowledge
  have J := UniformBits.composition new g h all permitted loss cost β joint L
    secure hide (fun j => (H j).complete) (fun j => (H j).privateView)
  have I := Relative.issuerBits new scheme p all rules permitted loss ζ β s b c issued L secure calls
  have A : (∑ j, loss j) = α + ∑ j, ε j := Fin.sum_univ_succ loss
  have B : (∑ j, cost j) = δ₀ + ∑ j, δ j := Fin.sum_univ_succ cost
  erw [A,B] at J
  erw [A] at I
  exact ⟨J.1,J.2.1,J.2.2,I⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange
