-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedGuarantees

/-! # One committed-disclosure proof and one additional relation

Read the two-element typed packet as (commitments, CD proof,
predicate proof). This specialization uses the explicit set guard,
verification and witness conditions. The quantitative conclusion
retains a single binding charge. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Single

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G PK A Context : Type} {L N : ℕ}
    {width : Fin 1 → ℕ} {Public Aux : Fin 1 → Type}
    (c : Commitment F R U G) (verify : PK → (Fin L → F) → A → Prop)
    (phi : (p : Fin 1) → (Fin (width p) → Fin L) → Public p → List F → Aux p → Prop)
local notation "Stmt" => Statement F Context L N width Public
local notation "CD" => CoreStatement F G Context PK L N
local notation "Rel" => PredicateStatement G Context
local notation "CW" => AuthWitness F A R L N
variable {S₀ Y₀ : Type} {S Y : Fin 1 → Type}
variable (core : Algorithms U S₀ (CoreStatement F G Context PK L N) Y₀ (AuthWitness F A R L N))
    (plugins : ∀ i, Algorithms U (S i) (PredicateStatement G Context (Public i) L N (width i))
      (Y i) (EvidenceAt F R (Aux i) (width i)))

local notation "q" => (request (N := N) (Context := Context) verify phi)
local notation "a" => coreSystem c verify core
local notation "b" => pluginSystems c phi plugins
local notation "cp" => corePort c verify phi core
local notation "pp" => pluginPorts c verify phi plugins

local notation "sys" => system c verify phi core plugins
local notation "sim" => links c verify phi core plugins
local notation "Params" => U × Parameters (Slots S₀ S)
local notation "Proof" => (Fin N → G) × Parameters (Slots Y₀ Y)
local notation "Wit" => ((Fin L → F) × A × Parameters Aux)
local notation "ProofClass" => Individual.Admissible Unit Params (Stmt × PK) Proof Wit
local notation "direct" => game c verify phi core plugins
local notation "whole" => Composite.task sys c
local notation "model" => showProof c verify phi core plugins

local notation "bare" => algorithms c verify phi core plugins
local notation "lifted" => internal c verify phi core plugins

def guard (z : Stmt) : Prop :=
  (∀ i ∈ List.ofFn (z.committed ∘ z.pick 0), i ∈ List.ofFn z.committed) ∧
  (∀ i ∈ List.ofFn z.committed, i.val < L) ∧
  (∀ i ∈ z.disclosed.map Prod.fst, i.val < L) ∧
  (z.disclosed.map Prod.fst).Disjoint (List.ofFn z.committed)

theorem sets (z : Stmt) : guard z := by
  refine ⟨?_,fun i _ => i.isLt,fun i _ => i.isLt,z.disjoint⟩
  intro i hi
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
  exact List.mem_ofFn.mpr ⟨z.pick 0 j,rfl⟩

theorem verify_iff (h : Params) (z : Stmt) (pk : PK) (π : Proof) :
    (direct).check () h (z,pk) π ↔
      core.check h.1 (h.2 0) (coreInput z pk π.1) (π.2 0) ∧
      (plugins 0).check h.1 (h.2 1) (predicateInput z 0 π.1) (π.2 1) ∧ guard z := by
  constructor
  · intro step
    exact ⟨step.1,step.2 0,sets z⟩
  · rintro ⟨cd,extra,_⟩
    refine ⟨cd,fun i => ?_⟩
    have e : i = 0 := Subsingleton.elim _ _
    subst i
    exact extra

theorem witness_iff (z : Stmt) (pk : PK) (w : Wit) :
    (direct).relation () (z,pk) w ↔
      verify pk w.1 w.2.1 ∧ (∀ d ∈ z.disclosed, w.1 d.1 = d.2) ∧
      phi 0 (z.committed ∘ z.pick 0) (z.input 0)
        (List.ofFn (w.1 ∘ z.committed ∘ z.pick 0)) (w.2.2 0) := by
  constructor
  · intro h
    exact ⟨h.1,h.2.1,h.2.2 0⟩
  · rintro ⟨signed,disclosed,valid⟩
    refine ⟨signed,disclosed,fun i => ?_⟩
    have e : i = 0 := Subsingleton.elim _ _
    subst i
    exact valid

theorem composition [DecidableEq F]
    (r : Rules U S₀ CD Y₀ CW)
    (t : ∀ i, Rules U (S i) (Rel (Public i) L N (width i)) (Y i)
      (EvidenceAt F R (Aux i) (width i)))
    (joint : ProofClass) (permitted : Composite.BindingProgram U F R → Prop)
    (dummy : F) (β ε₀ ε₁ δ₀ δ₁ : ℝ≥0∞)
    (cd : Laws a r ε₀ δ₀) (extra : Laws (b 0) (t 0) ε₁ δ₁)
    (ok : Composite.Closed sys c sim (combine r t) (lifted joint) permitted)
    (hide : c.PublicHiding) (secure : Composite.Secure c permitted β) :
    (bare dummy).Complete ∧ (direct).Knowledge (pure ()) joint (ε₀ + ε₁ + β) ∧
      (bare dummy).Private (δ₀ + δ₁) := by
  have side (i : Fin 1) : Laws (b i) (t i) ε₁ δ₁ := by
    have e : i = 0 := Subsingleton.elim _ _
    subst i
    exact extra
  have H := Typed.compose c verify phi core plugins r t joint permitted dummy β ε₀ δ₀
    (fun _ => ε₁) (fun _ => δ₁) cd side ok hide secure
  simpa using H

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Single
