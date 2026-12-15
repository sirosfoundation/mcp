-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.CoreSubstitution

/-! # Reusing a local knowledge theorem under core replacement

A local prover samples an auxiliary input and its coins from the public
parameters. It returns a vector of commitments and an optional proof
for one predicate. Projecting the *new* joint prover gives exactly this
game, with its sampled public key and tape. The local knowledge theorem
must cover that projected prover. Neither a shared bound for arbitrary
provers nor the efficiency of the readers follows from substitution.

The error assigned to the new core and the binding advantage refer to
the new execution. No step compares them to the old advantages. -/

namespace Socket.Credential.Disclosure.Request

open Independent OracleComp OracleSpec ENNReal

variable {F G PK Cred Context PK' Cred' Tape B : Type} {L N P : ℕ} {Y : Fin P → Type}
  (X : Request F PK Cred Context L N P)

structure LocalProver (G S Z : Type) (N : ℕ) where
  setup : PedGens G → ProbComp S
  prove : PedGens G → S → (Fin N → G) × Option Z

def projectProver (A : Protocol.Prover G PK Tape N (Packages B Y)) (p : Fin P) :
    LocalProver G (PK × Tape) (Y p) N where
  setup := A.setup
  prove g s := let out := A.prove g s.1 s.2
               (out.1, out.2.map fun y => y p.succ)

abbrev ModuleReader (G S : Type) (p : Fin P) :=
  PedGens G → S → ProbComp (Option ((Fin (X.width p) → F × F) × X.Aux p))

abbrev CoreReader (G Tape B : Type) (Y : Fin P → Type) :=
  PedGens G → PK → Tape → Layout.Transcript G N (Packages B Y) → ProbComp (X.LocalReturn 0)

def readers (e : X.CoreReader G Tape B Y) (r : ∀ p, X.ModuleReader G (PK × Tape) p) :
    Protocol.Readers X G Tape (Packages B Y) :=
  Fin.cases (motive := fun i =>
    PedGens G → PK → Tape → Layout.Transcript G N (Packages B Y) → ProbComp (X.LocalReturn i))
    e (fun p g pk t _ => r p g (pk,t))

variable [Field F] [AddCommGroup G] [Module F G] (M : X.Plugins G Y)
  (setupG : ProbComp (PedGens G))

def moduleTrial {S : Type} (p : Fin P) (A : LocalProver G S (Y p) N)
    (r : X.ModuleReader G S p) := do
  let g ← setupG
  let s ← A.setup g
  Prod.mk (g,A.prove g s) <$> r g s

noncomputable def moduleError {S : Type} (p : Fin P) (A : LocalProver G S (Y p) N)
    (r : X.ModuleReader G S p) : ℝ≥0∞ :=
  Pr{let z ← X.moduleTrial setupG p A r}[
    (∃ y, z.1.2.2 = some y ∧
      (M p).check z.1.1 ((X.context,z.1.2.1),z.1.2.1 ∘ X.select p) y) ∧
    ¬ (∃ op u, z.2 = some (op,u) ∧
      (∀ j, Opens z.1.1 (z.1.2.1 (X.select p j)) (op j)) ∧
      X.predicate p (List.ofFn fun j => (op j).1) u)]

abbrev ClassOfProvers (G : Type) (N : ℕ) (Y : Fin P → Type) :=
  ∀ p, (S : Type) → LocalProver G S (Y p) N → Prop

/-- A theorem for a family of projected adversaries. The input type
and allowable provers must include those of any proposed replacement. -/
def ModuleKnowledge (allowed : ClassOfProvers G N Y) (δ : Fin P → ℝ≥0∞) : Prop :=
  ∀ p S A, allowed p S A → ∃ r, X.moduleError M setupG p A r ≤ δ p

theorem moduleKnowledge_replace (v : PK' → (Fin L → F) → Cred' → Prop)
    (allowed : ClassOfProvers G N Y) (δ : Fin P → ℝ≥0∞) :
    (X.replace v).ModuleKnowledge M setupG allowed δ ↔ X.ModuleKnowledge M setupG allowed δ :=
  Iff.rfl

variable (gate : PedGens G → (Fin N → G) → Bool) (C : X.Core G B)
  (A : Protocol.Prover G PK Tape N (Packages B Y)) (e : X.CoreReader G Tape B Y)
  (r : ∀ p, X.ModuleReader G (PK × Tape) p)

local notation "I" => X.install gate C M
local notation "E" => X.readers e r

theorem projectedError_eq (p : Fin P) :
    (I).localError A E setupG p.succ = X.moduleError M setupG p (projectProver A p) (r p) := by
  let cut := fun z : ((PedGens G × X.scheme.Key × Tape × Output PK G N (Packages B Y)) ×
      X.LocalReturn p.succ) => show (PedGens G × (Fin N → G) × Option (Y p)) ×
        Option ((Fin (X.width p) → F × F) × X.Aux p) from
    ((z.1.1,(z.1.2.2.2.2.1,z.1.2.2.2.2.2.map fun y => y p.succ)),z.2)
  have heq : X.moduleTrial setupG p (projectProver A p) (r p) =
      cut <$> (I).trial A E setupG p.succ := by
    simp only [moduleTrial,Protocol.trial,Projections.original,Projections.originalAt,
      map_bind,bind_assoc,bind_map_left,Functor.map_map]
    rfl
  rw [Protocol.localError,moduleError,heq,prEvent_map]
  apply le_antisymm
  · apply prEvent_mono
    rintro ⟨⟨g,pk,t,pk',c,out⟩,v⟩ ⟨⟨y,hy,h⟩,miss⟩
    exact ⟨⟨y p.succ,congrArg (Option.map fun y => y p.succ) hy,h⟩,miss⟩
  · apply prEvent_mono
    rintro ⟨⟨g,pk,t,pk',c,out⟩,v⟩ ⟨⟨y,hy,h⟩,miss⟩
    change out.map (fun x => x p.succ) = some y at hy
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp hy
    exact ⟨⟨b,hb,h⟩,miss⟩

/- Inspecting a module return is unnecessary in the core trial. -/
omit [Field F] [Module F G] in
theorem coreTrial_independent (other : ∀ p, X.ModuleReader G (PK × Tape) p) :
    (I).trial A E setupG 0 = (I).trial A (X.readers e other) setupG 0 := rfl

theorem coreError_independent (other : ∀ p, X.ModuleReader G (PK × Tape) p) :
    (I).localError A E setupG 0 = (I).localError A (X.readers e other) setupG 0 := rfl

variable [DecidableEq F] [DecidableEq G]

/-- Instantiate the module knowledge guarantees with the new joint
prover. The core reader is supplied separately. Its component error is
measured on entry zero only. The binding client uses the selected
readers in the new experiment. -/
theorem installedKnowledge
    (nonzero : ∀ g ∈ support setupG, g.Y1 ≠ 0)
    (allowed : ClassOfProvers G N Y) (δ : Fin P → ℝ≥0∞)
    (modules : X.ModuleKnowledge M setupG allowed δ)
    (eligible : ∀ p, allowed p (PK × Tape) (projectProver A p)) :
    ∃ r : ∀ p, X.ModuleReader G (PK × Tape) p,
    let d := (I).projected A (X.readers e r)
    (Prod.fst <$> d.joint setupG =ᵈ d.original setupG) ∧
      Pr{let z ← d.joint setupG}[
        (I).accepts z.1.1 z.1.2.1 z.1.2.2.2.2 ∧
        ¬ X.Returned z.1.1 z.1.2.1 z.1.2.2.2 z.2.1 z.2.2] ≤
      (I).localError A (X.readers e r) setupG 0 + (∑ p, δ p) + d.bindingAdvantage setupG := by
  have localBounds := fun p => modules p _ _ (eligible p)
  choose read err using localBounds
  have law := (I).knowledge A (X.readers e read) setupG nonzero
  refine ⟨read,law.1,law.2.trans ?_⟩
  rw [Fin.sum_univ_succ]
  refine add_le_add (add_le_add le_rfl (Finset.sum_le_sum ?_)) le_rfl
  intro p _
  rw [X.projectedError_eq M setupG gate C A e read p]
  exact err p

/-- Use the module theorem proved for the original request directly
with a new issuer key, credential type, proof type, prover and core
reader. Admissibility of the new projections remains a hypothesis. -/
theorem replacementKnowledge
    (v : PK' → (Fin L → F) → Cred' → Prop)
    (C' : (X.replace v).Core G B)
    (A' : Protocol.Prover G PK' Tape N (Packages B Y))
    (e' : (X.replace v).CoreReader G Tape B Y)
    (nonzero : ∀ g ∈ support setupG, g.Y1 ≠ 0)
    (allowed : ClassOfProvers G N Y) (δ : Fin P → ℝ≥0∞)
    (modules : X.ModuleKnowledge M setupG allowed δ)
    (eligible : ∀ p, allowed p (PK' × Tape) (projectProver A' p)) :
    ∃ r : ∀ p, X.ModuleReader G (PK' × Tape) p,
    let i := (X.replace v).install gate C' M
    let d := i.projected A' ((X.replace v).readers e' r)
    (Prod.fst <$> d.joint setupG =ᵈ d.original setupG) ∧
      Pr{let z ← d.joint setupG}[
        i.accepts z.1.1 z.1.2.1 z.1.2.2.2.2 ∧
        ¬ (X.replace v).Returned z.1.1 z.1.2.1 z.1.2.2.2 z.2.1 z.2.2] ≤
      i.localError A' ((X.replace v).readers e' r) setupG 0 + (∑ p, δ p) +
        d.bindingAdvantage setupG :=
  (X.replace v).installedKnowledge M setupG gate C' A' e' nonzero allowed δ modules eligible

end Socket.Credential.Disclosure.Request
