-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.PortableComposition

/-! # Committed disclosure and predicates on selected signed positions

Typed version of the two relations in Vision, §3.1, for an arbitrary
number of predicates. Indices are zero-based. The witness for committed
disclosure uses the coins of the committed positions as required by
the defining equation. The shared context is a pair. It has no assumed
byte encoding. Neither proof receives the other proof as an input. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G PK A Context : Type} {L N P : ℕ}
    {width : Fin P → ℕ} {Public Aux : Fin P → Type}
    (c : Commitment F R U G) (verify : PK → (Fin L → F) → A → Prop)
    (phi : (p : Fin P) → (Fin (width p) → Fin L) → Public p → List F → Aux p → Prop)

/-- The prover may select this entire well-formed statement after
seeing public parameters. Subset membership is enforced by types. -/
structure Statement (F Context : Type) (L N : ℕ) {P : ℕ}
    (width : Fin P → ℕ) (Public : Fin P → Type) where
  context : Context
  disclosed : List (Fin L × F)
  committed : Fin N → Fin L
  pick : ∀ p : Fin P, Fin (width p) → Fin N
  input : ∀ p, Public p
  unique : Function.Injective committed
  distinct : (disclosed.map Prod.fst).Nodup
  disjoint : (disclosed.map Prod.fst).Disjoint (List.ofFn committed)
  subset : ∀ p, Function.Injective (pick p)

structure CoreStatement (F G Context PK : Type) (L N : ℕ) where
  issuer : PK
  disclosed : List (Fin L × F)
  committed : Fin N → Fin L
  context : Context × (Fin N → G)

structure PredicateStatement (G Context X : Type) (L N k : ℕ) where
  positions : Fin k → Fin L
  selected : Fin k → G
  input : X
  context : Context × (Fin N → G)

abbrev AuthWitness (F A R : Type) (L N : ℕ) :=
  (Fin L → F) × A × (Fin N → R)

abbrev EvidenceAt (F R B : Type) (k : ℕ) := (Fin k → F × R) × B

local notation "Stmt" => Statement F Context L N width Public
local notation "CD" => CoreStatement F G Context PK L N
local notation "Rel" => PredicateStatement G Context

def credential (u : U) (x : CD) (w : AuthWitness F A R L N) : Prop :=
  verify x.issuer w.1 w.2.1 ∧ (∀ a ∈ x.disclosed, w.1 a.1 = a.2) ∧
  ∀ j, x.context.2 j = c.apply u (w.1 (x.committed j)) (w.2.2 j)

def predicate (p : Fin P) (u : U) (x : Rel (Public p) L N (width p))
    (w : EvidenceAt F R (Aux p) (width p)) : Prop :=
  (∀ j, x.selected j = c.apply u (w.1 j).1 (w.1 j).2) ∧
  phi p x.positions x.input (List.ofFn fun j => (w.1 j).1) w.2

def request (z : Stmt) : Request F PK A Context L N P where
  context := z.context
  verify := verify
  revealed := z.disclosed
  committed := z.committed
  width := width
  select := z.pick
  Aux := Aux
  predicate p := phi p (z.committed ∘ z.pick p) (z.input p)
  unique := z.unique
  distinct := z.distinct
  disjoint := z.disjoint
  subset := z.subset

def coreInput (z : Stmt) (pk : PK) (v : Fin N → G) : CD :=
  ⟨pk,z.disclosed,z.committed,z.context,v⟩

def predicateInput (z : Stmt) (p : Fin P) (v : Fin N → G) :
    Rel (Public p) L N (width p) :=
  ⟨z.committed ∘ z.pick p,v ∘ z.pick p,z.input p,z.context,v⟩

/-- Module p uses exactly the signed positions that correspond to
its commitment slots, with their original order and common context. -/
theorem positions (z : Stmt) (p : Fin P) (v : Fin N → G) (pk : PK) :
    let a := coreInput z pk v
    let d := predicateInput z p v
    a.context = d.context ∧ d.positions = a.committed ∘ z.pick p ∧
    d.selected = a.context.2 ∘ z.pick p ∧
    Function.Injective d.positions ∧
    (z.disclosed.map Prod.fst).Disjoint (List.ofFn d.positions) := by
  refine ⟨rfl,rfl,rfl,z.unique.comp (z.subset p),?_⟩
  intro i hi h
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
  exact z.disjoint hi (List.mem_ofFn.mpr ⟨z.pick p j,rfl⟩)

def claim (z : Stmt) (pk : PK) (m : Fin L → F) (a : A) (aux : ∀ p, Aux p) : Prop :=
  verify pk m a ∧ (∀ d ∈ z.disclosed, m d.1 = d.2) ∧
    ∀ p, phi p (z.committed ∘ z.pick p) (z.input p)
      (List.ofFn (m ∘ z.committed ∘ z.pick p)) (aux p)

theorem one_vector (z : Stmt) (pk : PK) (m : Fin L → F) (a : A)
    (aux : ∀ p, Aux p) :
    (request verify phi z).Valid pk ⟨m,a,aux⟩ ↔ claim verify phi z pk m a aux := Iff.rfl

theorem swap {PK' A' : Type} (auth : PK' → (Fin L → F) → A' → Prop)
    (z : Stmt) (pk : PK) (m : Fin L → F) (a : A) (aux : ∀ p, Aux p)
    (ok : claim verify phi z pk m a aux) (pk' : PK') (a' : A') (fresh : auth pk' m a') :
    claim auth phi z pk' m a' aux := ⟨fresh,ok.2⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed
