-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedGame

/-! # The three guarantees for the direct typed presentation

A statement can be chosen after public setup. The game uses one signed
vector and the predicate witnesses. The prover and simulator are the
explicit calls in TypedPresentation. The cryptographic security of the
component games and eligibility of the indicated programs are premises. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G PK A Context : Type} {L N P : ℕ}
    {width : Fin P → ℕ} {Public Aux : Fin P → Type}
    (c : Commitment F R U G) (verify : PK → (Fin L → F) → A → Prop)
    (phi : (p : Fin P) → (Fin (width p) → Fin L) → Public p → List F → Aux p → Prop)
local notation "Stmt" => Statement F Context L N width Public
local notation "CD" => CoreStatement F G Context PK L N
local notation "Rel" => PredicateStatement G Context
local notation "CW" => AuthWitness F A R L N
variable {S₀ Y₀ : Type} {S Y : Fin P → Type}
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

theorem perfect (dummy : F) (h : (model dummy).Complete) :
    (bare dummy).Complete := by
  rintro ⟨⟩ ⟨z,pk⟩ w good
  rw [honest_eq]
  have ok : (whole).relation () (z,pk) (attach c verify phi core plugins z w) :=
    ⟨⟨w.1,w.2.1,w.2.2⟩,rfl,good⟩
  have H := h _ _ _ ok
  simp only [game,← verification c verify phi core plugins]
  exact H

theorem private_view (dummy : F) (δ : ℝ≥0∞) (h : (model dummy).Private δ) :
    (bare dummy).Private δ := by
  rintro ⟨⟩ ⟨z,pk⟩ w good
  rw [honest_eq,simulated_eq]
  exact h () (z,pk) (attach c verify phi core plugins z w) ⟨⟨w.1,w.2.1,w.2.2⟩,rfl,good⟩

theorem extract (j : ProofClass) (ε : ℝ≥0∞)
    (h : (whole).Knowledge (pure ()) (lifted j) ε) :
    (direct).Knowledge (pure ()) j ε := by
  intro T p ok
  obtain ⟨e,good,small⟩ := h T p ok
  exact ⟨_,good,(miss c verify phi core plugins p e).trans small⟩





variable [DecidableEq F]

/-- Every security assumption on a predicate refers to the native
predicate game. It does not depend on the authentication algorithm.
The program-closure condition does depend on the full construction. -/
theorem compose
    (r : Rules U S₀ CD Y₀ CW)
    (t : ∀ i, Rules U (S i) (Rel (Public i) L N (width i)) (Y i)
      (EvidenceAt F R (Aux i) (width i)))
    (joint : ProofClass) (permitted : Composite.BindingProgram U F R → Prop)
    (dummy : F) (β ε₀ δ₀ : ℝ≥0∞) (ε δ : Fin P → ℝ≥0∞)
    (cd : Laws a r ε₀ δ₀)
    (additional : ∀ p, Laws (b p) (t p) (ε p) (δ p))
    (ok : Composite.Closed sys c sim (combine r t) (lifted joint) permitted)
    (hide : c.PublicHiding) (secure : Composite.Secure c permitted β) :
    (bare dummy).Complete ∧
    (direct).Knowledge (pure ()) joint ((ε₀ + ∑ p, ε p) + β) ∧
    (bare dummy).Private (δ₀ + ∑ p, δ p) := by
  have H := each b a r t ε₀ δ₀ ε δ cd additional
  have J := Composite.compose sys c sim (combine r t) (lifted joint) β
    (Fin.cons (α := fun _ => ℝ≥0∞) ε₀ ε)
    dummy (Fin.cons (α := fun _ => ℝ≥0∞) δ₀ δ) ok secure (fun i => (H i).knowledge)
    (fun i => (H i).complete) (fun i => (H i).privateView) hide
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ] at J
  exact ⟨perfect c verify phi core plugins dummy J.1,
    extract c verify phi core plugins joint _ J.2.1,
    private_view c verify phi core plugins dummy _ J.2.2⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed
