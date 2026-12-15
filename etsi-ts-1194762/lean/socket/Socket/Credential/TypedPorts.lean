-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedStatements

/-! # Canonical proof interfaces for committed disclosure

Take the signature test and predicates as inputs. Local algorithms use
the public statements and witnesses from TypedStatements. This supplies
both port directions with no additional agreement hypothesis. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G PK A Context : Type} {L N P : ℕ}
    {width : Fin P → ℕ} {Public Aux : Fin P → Type}
    (c : Commitment F R U G) (verify : PK → (Fin L → F) → A → Prop)
    (phi : (p : Fin P) → (Fin (width p) → Fin L) → Public p → List F → Aux p → Prop)

structure Algorithms (U S X Y W : Type) where
  setup : ProbComp S
  check : U → S → X → Y → Prop
  prove : S → U → X → W → ProbComp Y
  simulated : ProbComp S
  simulate : S → U → X → ProbComp Y

def Algorithms.forRelation {U S X Y W : Type} (a : Algorithms U S X Y W)
    (r : U → X → W → Prop) : Method U S X Y W :=
  ⟨a.setup,r,a.check,a.prove,a.simulated,a.simulate⟩

local notation "Stmt" => Statement F Context L N width Public
local notation "CD" => CoreStatement F G Context PK L N
local notation "Rel" => PredicateStatement G Context
local notation "CW" => AuthWitness F A R L N
variable {S₀ Y₀ : Type} {S Y : Fin P → Type}

def coreSystem (alg : Algorithms U S₀ CD Y₀ CW) :=
  alg.forRelation (credential c verify)

def pluginSystems (alg : ∀ i, Algorithms U (S i) (Rel (Public i) L N (width i))
    (Y i) (EvidenceAt F R (Aux i) (width i))) :=
  fun i => (alg i).forRelation (predicate c phi i)

variable (core : Algorithms U S₀ (CoreStatement F G Context PK L N) Y₀ (AuthWitness F A R L N))
    (plugins : ∀ i, Algorithms U (S i) (PredicateStatement G Context (Public i) L N (width i))
      (Y i) (EvidenceAt F R (Aux i) (width i)))

local notation "q" => (request (N := N) (Context := Context) verify phi)
local notation "a" => coreSystem c verify core
local notation "b" => pluginSystems c phi plugins


def corePort : Port q c 0 a where
  input := coreInput
  write _ t := (t.2.1,t.2.2,fun j => (t.1 j).2)
  read z w := (fun j => (w.1 (z.committed j),w.2.2 j), w.1,w.2.1)
  honest u x pk v t h := by
    change (∀ j, v j = c.apply u (t.1 j).1 (t.1 j).2) ∧
      verify pk t.2.1 t.2.2 ∧ (∀ d ∈ x.disclosed, t.2.1 d.1 = d.2) ∧
      (∀ j, (t.1 j).1 = t.2.1 (x.committed j)) at h
    refine ⟨h.2.1,h.2.2.1,fun j => ?_⟩
    exact (h.1 j).trans (congrArg (fun m => c.apply u m (t.1 j).2) (h.2.2.2 j))
  extract _ _ _ _ _ h := ⟨h.2.2,h.1,h.2.1,fun _ => rfl⟩

def pluginPorts (p : Fin P) : Plugin q c (fun _ _ => True) p (b p) where
  input z ctx v selected := ⟨z.committed ∘ z.pick p,selected,z.input p,ctx,v⟩
  write _ := id
  read _ := id
  honest _ _ _ _ _ _ h := h
  extract _ _ _ _ _ _ h := h

local notation "cp" => corePort c verify phi core
local notation "pp" => pluginPorts c verify phi plugins

def system := assembled q c (fun _ _ => True) a b cp pp (fun _ => trivial)
def links := within q c (fun _ _ => True) a b cp pp (fun _ => trivial)
def showProof := Composite.protocol (system c verify phi core plugins) c
  (links c verify phi core plugins)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed
