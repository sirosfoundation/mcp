-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.PortablePlugin

/-! # A core substitution rule for the three security properties

Install a new core for a new key and credential type. No premise about
the old core's strength is needed. The predicate methods and their
individual security statements stay unchanged. Admissibility must hold
for the clients induced by the new system and its choice of context. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G PK A Context I PK' A' : Type} {L N P : ℕ}
    (q : I → Request F PK A Context L N P) (c : Commitment F R U G)
    (allowed : I → Context → Prop)

open Composite

abbrev Rules (U S X Y W : Type) := Individual.Admissible Unit S (U × X) Y W

structure Laws {U S X Y W : Type} (a : Method U S X Y W) (r : Rules U S X Y W)
    (ε δ : ℝ≥0∞) : Prop where
  complete : a.proof.Complete
  knowledge : (a.task.single a.setup).Knowledge (pure ()) r ε
  privateView : a.proof.Private δ

variable {S X Y W : Fin P → Type} {S₀ X₀ Y₀ W₀ : Type}
    (b : ∀ i, Method U (S i) (X i) (Y i) (W i))
    (pp : ∀ j, Plugin q c allowed j (b j))
    (verify : I → PK' → (Fin L → F) → A' → Prop)
    (ctx : I → Context) (ok : ∀ x, allowed x (ctx x))
    (a : Method U S₀ X₀ Y₀ W₀)
    (cp : Port (change q verify ctx) c 0 a)

local notation "req" => change q verify ctx
local notation "reuse" => (fun j => Plugin.reuse (pp j) verify ctx)
local notation "system" => assembled req c allowed a b cp reuse ok
local notation "adapters" => within req c allowed a b cp reuse ok

def combine (r : Rules U S₀ X₀ Y₀ W₀)
    (t : ∀ i, Rules U (S i) (X i) (Y i) (W i)) :
    ∀ i, Rules U (Slots S₀ S i) (Slots X₀ X i) (Slots Y₀ Y i) (Slots W₀ W i) :=
  Fin.cases (motive := fun i =>
    Rules U (Slots S₀ S i) (Slots X₀ X i) (Slots Y₀ Y i) (Slots W₀ W i)) r t

variable (r : Rules U S₀ X₀ Y₀ W₀)
    (t : ∀ i, Rules U (S i) (X i) (Y i) (W i))
    (ε₀ δ₀ : ℝ≥0∞) (ε δ : Fin P → ℝ≥0∞)

theorem each (base : Laws a r ε₀ δ₀)
    (modules : ∀ i, Laws (b i) (t i) (ε i) (δ i)) (i : Fin (P+1)) :
    Laws (methods a b i) (combine r t i) (Fin.cons (α := fun _ => ℝ≥0∞) ε₀ ε i) (Fin.cons (α := fun _ => ℝ≥0∞) δ₀ δ i) := by
  cases i using Fin.cases with
  | zero => exact base
  | succ i => exact modules i

variable [DecidableEq F]

/-- The new system uses the new core for authentication and the very same
predicate methods. Only closures for this new joint program are invoked. -/
theorem substitute (dummy : F)
    (joint : Individual.Admissible Unit (U × Parameters (Slots S₀ S)) (I × PK')
      ((Fin N → G) × Parameters (Slots Y₀ Y)) (Witness system))
    (permitted : BindingProgram U F R → Prop) (β : ℝ≥0∞)
    (base : Laws a r ε₀ δ₀) (modules : ∀ i, Laws (b i) (t i) (ε i) (δ i))
    (okPrograms : Closed system c adapters (combine r t) joint permitted)
    (hide : c.PublicHiding) (secure : Secure c permitted β) :
    (protocol system c adapters dummy).Complete ∧
    (task system c).Knowledge (pure ()) joint ((ε₀ + ∑ i, ε i) + β) ∧
    (protocol system c adapters dummy).Private (δ₀ + ∑ i, δ i) := by
  have H := each b a r t ε₀ δ₀ ε δ base modules
  have J := compose system c adapters (combine r t) joint β (Fin.cons (α := fun _ => ℝ≥0∞) ε₀ ε)
    dummy (Fin.cons (α := fun _ => ℝ≥0∞) δ₀ δ) okPrograms secure (fun i => (H i).knowledge)
    (fun i => (H i).complete) (fun i => (H i).privateView) hide
  simpa only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ] using J

omit [DecidableEq F] in
theorem same_claim (x : I) (pk : PK) (w : (q x).Witness) (old : (q x).Valid pk w)
    (pk' : PK') (w' : A') (h : verify x pk' w.messages w') :
    (req x).Valid pk' (issue (q x) (verify x) (ctx x) w w') :=
  issued (q x) w old (verify x) (ctx x) h

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular
