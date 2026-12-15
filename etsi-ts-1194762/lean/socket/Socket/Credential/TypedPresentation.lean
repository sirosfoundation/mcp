-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedPorts

/-! # The explicit typed algorithms and their assembled implementation

The direct presenter first commits once per position. It calls the
credential prover with the committed coins and each predicate with
the selected value and the very same coin. The verifier applies the
two kinds of local checks. The index guard is enforced by Statement. -/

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

def verifier (h : Params) (z : Stmt) (pk : PK) (π : Proof) : Prop :=
  core.check h.1 (h.2 0) (coreInput z pk π.1) (π.2 0) ∧
  ∀ p : Fin P, (plugins p).check h.1 (h.2 p.succ) (predicateInput z p π.1) (π.2 p.succ)

def present (h : Params) (z : Stmt) (pk : PK) (m : Fin L → F)
    (auth : A) (aux : ∀ i, Aux i) : ProbComp Proof := do
  let ρ ← c.tape N h.1
  let v := c.vector h.1 (m ∘ z.committed) ρ
  let cd ← core.prove (h.2 0) h.1 (coreInput z pk v) (m,auth,ρ)
  let rest ← packages (Y := Y) (fun p =>
    (plugins p).prove (h.2 p.succ) h.1 (predicateInput z p v)
      ((fun j => (m (z.committed (z.pick p j)), ρ (z.pick p j))),aux p))
  pure (v,Fin.cons (α := Slots Y₀ Y) cd rest)

def simulate (dummy : F) (h : Params) (z : Stmt) (pk : PK) : ProbComp Proof := do
  let v ← (c.withDummy dummy).zeros N h.1
  let cd ← core.simulate (h.2 0) h.1 (coreInput z pk v)
  let rest ← packages (Y := Y)
    (fun p => (plugins p).simulate (h.2 p.succ) h.1 (predicateInput z p v))
  pure (v,Fin.cons (α := Slots Y₀ Y) cd rest)

theorem verification (h : Params) (z : Stmt) (pk : PK) (π : Proof) :
    (Composite.task sys c).check () h (z,pk) π ↔ verifier core plugins h z pk π := by
  constructor
  · intro pass
    exact ⟨pass 0,fun p => pass p.succ⟩
  · intro pass i
    cases i using Fin.cases with
    | zero => exact pass.1
    | succ p => exact pass.2 p

theorem presentation (dummy : F) (h : Params) (z : Stmt) (pk : PK) (m : Fin L → F)
    (auth : A) (aux : ∀ i, Aux i) :
    (showProof c verify phi core plugins dummy).prove h () (z,pk) ⟨z,m,auth,aux⟩ =
      present c core plugins h z pk m auth aux := by
  change Composite.prove sys c h (z,pk) _ = _
  rw [Composite.prove,present]
  simp only [packages,map_eq_bind_pure_comp,bind_assoc,Function.comp_def,pure_bind]
  rfl

theorem simulation (dummy : F) (h : Params) (z : Stmt) (pk : PK) :
    (showProof c verify phi core plugins dummy).simulate h () (z,pk) =
      simulate c core plugins dummy h z pk := by
  simp only [showProof,Composite.protocol,simulate,packages,map_eq_bind_pure_comp,bind_assoc,
    Function.comp_def,pure_bind]
  rfl

theorem relation (z : Stmt) (pk : PK) (w : Composite.Witness sys) :
    (Composite.task sys c).relation () (z,pk) w ↔
      ∃ (m : Fin L → F) (auth : A) (aux : ∀ i, Aux i),
        w = ⟨z,m,auth,aux⟩ ∧ claim verify phi z pk m auth aux := by
  constructor
  · rintro ⟨⟨m,auth,aux⟩,rfl,ok⟩
    exact ⟨m,auth,aux,rfl,ok⟩
  · rintro ⟨m,auth,aux,rfl,ok⟩
    exact ⟨⟨m,auth,aux⟩,rfl,ok⟩


def publicSetup : ProbComp Params := do
  let u ← c.setup
  let main ← core.setup
  let rest ← packages (Y := S) (fun p => (plugins p).setup)
  pure (u,Fin.cons (α := Slots S₀ S) main rest)

def simulatedSetup : ProbComp Params := do
  let u ← c.setup
  let main ← core.simulated
  let rest ← packages (Y := S) (fun p => (plugins p).simulated)
  pure (u,Fin.cons (α := Slots S₀ S) main rest)

theorem setup (dummy : F) :
    (showProof c verify phi core plugins dummy).setup =
      publicSetup c core plugins := by
  simp only [showProof,Composite.protocol,Composite.task,publicSetup,ceremony,Ceremony.params,
    Ceremony.publicDraw,packages,id_map]
  simp only [map_eq_bind_pure_comp,bind_assoc,Function.comp_def,pure_bind]
  rfl

theorem fake_setup (dummy : F) :
    (showProof c verify phi core plugins dummy).simulated =
      simulatedSetup c core plugins := by
  simp only [showProof,Composite.protocol,simulatedSetup,packages,map_eq_bind_pure_comp,bind_assoc,
    Function.comp_def,pure_bind]
  rfl

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed
