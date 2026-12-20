-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedPresentation

/-! # A game with the explicit credential witness

Keep only the authenticated message vector, its authenticator and the
predicate witnesses. There is no commitment randomness or repeated
statement tag in the joint witness. The same setup, presentation,
verification and public simulation algorithms are used on both sides. -/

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


def game : Individual.Task Unit Params (Stmt × PK) Proof Wit where
  setup _ := publicSetup c core plugins
  check _ p x := verifier core plugins p x.1 x.2
  relation _ x w := claim verify phi x.1 x.2 w.1 w.2.1 w.2.2

local notation "direct" => game c verify phi core plugins
local notation "whole" => Composite.task sys c
local notation "model" => showProof c verify phi core plugins

def algorithms (dummy : F) : SystemProof direct where
  setup := publicSetup c core plugins
  independent _ := .rfl
  prove h _ x w := present c core plugins h x.1 x.2 w.1 w.2.1 w.2.2
  simulated := simulatedSetup c core plugins
  simulate h _ x := simulate c core plugins dummy h x.1 x.2

def attach (z : Stmt) (w : Wit) : Composite.Witness sys :=
  ⟨z,w.1,w.2.1,w.2.2⟩

def raw (w : Composite.Witness sys) : Wit := (w.2.messages,w.2.credential,w.2.aux)

theorem honest_eq (dummy : F) (z : Stmt) (pk : PK) (w : Wit) :
    (algorithms c verify phi core plugins dummy).honest () (z,pk) w =
      (model dummy).honest () (z,pk) (attach c verify phi core plugins z w) := by
  unfold SystemProof.honest
  erw [setup c verify phi core plugins dummy]
  exact congrArg (packet (publicSetup c core plugins))
    (funext fun h => (presentation c verify phi core plugins dummy h z pk w.1 w.2.1 w.2.2).symm)

theorem simulated_eq (dummy : F) (z : Stmt) (pk : PK) :
    (algorithms c verify phi core plugins dummy).fake () (z,pk) =
      (model dummy).fake () (z,pk) := by
  unfold SystemProof.fake
  erw [fake_setup c verify phi core plugins dummy]
  exact congrArg (packet (simulatedSetup c core plugins))
    (funext fun h => (simulation c verify phi core plugins dummy h z pk).symm)

variable {T : Type}


def read (r : Individual.Extractor Unit Params T (Composite.Witness sys)) : Individual.Extractor Unit Params T Wit :=
  fun _ h t => Option.map (raw c verify phi core plugins) <$> r () h t

def internal (j : ProofClass) :
    Individual.Admissible Unit Params (Stmt × PK) Proof (Composite.Witness sys) where
  prover := j.prover
  reader _ p' e' := j.reader _ p' (read c verify phi core plugins e')

def observe (z : Unit × Params × T × Option (Composite.Witness sys)) :
    Unit × Params × T × Option Wit :=
  (z.1,z.2.1,z.2.2.1,z.2.2.2.map (raw c verify phi core plugins))

theorem trial (p : Individual.Prover Unit Params (Stmt × PK) Proof T)
    (e : Individual.Extractor Unit Params T (Composite.Witness sys)) :
    (direct).trial (pure ()) p (read c verify phi core plugins e) =
      observe c verify phi core plugins <$> (whole).trial (pure ()) p e := by
  simp only [Individual.Task.trial,pure_bind,game,read,map_bind,bind_map_left,
    map_pure,observe]
  have h : (whole).setup () = publicSetup c core plugins :=
    by
      simp only [Composite.task,publicSetup,ceremony,Ceremony.params,Ceremony.publicDraw,
        packages,id_map]
      simp only [map_eq_bind_pure_comp,bind_assoc,Function.comp_def,pure_bind]
      rfl
  rw [h]

theorem miss (p : Individual.Prover Unit Params (Stmt × PK) Proof T)
    (e : Individual.Extractor Unit Params T (Composite.Witness sys)) :
    (direct).error (pure ()) p (read c verify phi core plugins e) ≤
      (whole).error (pure ()) p e := by
  rw [Individual.Task.error,trial,prEvent_map,Individual.Task.error]
  refine prEvent_mono _ _ _ ?_
  intro z h
  let v := p.choose z.1 z.2.1 z.2.2.1
  refine ⟨(verification c verify phi core plugins z.2.1 v.1.1 v.1.2 v.2).mpr h.1,?_⟩
  rintro ⟨w,ok,good⟩
  apply h.2
  obtain ⟨m,auth,aux,hw,valid⟩ :=
    (relation c verify phi core plugins v.1.1 v.1.2 w).mp good
  refine ⟨raw c verify phi core plugins w,congrArg (Option.map _) ok,?_⟩
  subst w
  exact valid

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed
