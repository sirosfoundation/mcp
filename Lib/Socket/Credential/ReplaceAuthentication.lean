-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.LocalParameters

/-! # Replacing authentication, with a freshly constructed context

The typed interface keeps the message type, public commitment scheme,
disclosures, selected positions and module predicates. A new issuer
key can require a new verifier context. In that case the module laws
must be uniform over all contexts used. There is no equality claim for
proof objects on different public inputs. -/

namespace Socket.Credential.Disclosure.Abstract

open Independent OracleComp OracleSpec ENNReal

variable {F R U G PK A Context PK' A' H B : Type} {L N P : ℕ}
    (X : Request F PK A Context L N P) (c : Commitment F R U G)
    {S Y : Fin P → Type}

/-- A component has a real public setup and a simulated public setup.
The simulated proof algorithm receives no private opening. -/
structure Component (U Input Private Params Proof : Type) where
  setup : U → ProbComp Params
  prove : U → Params → Input → Private → ProbComp Proof
  check : U → Params → Input → Proof → Prop
  simSetup : U → ProbComp Params
  simulate : U → Params → Input → ProbComp Proof

abbrev Core (R U G H B : Type) :=
  Component U (PK × X.Inputs G 0) ((Fin N → F × R) × (Fin L → F) × A) H B

abbrev Modules (R U G : Type) (S Y : Fin P → Type) :=
  ∀ p : Fin P, Component U ((Context × (Fin N → G)) × (Fin (X.width p) → G))
    ((Fin (X.width p) → F × R) × X.Aux p) (S p) (Y p)

abbrev Slots (H : Type) (S : Fin P → Type) : Fin (P+1) → Type := Fin.cases H S

variable (k : Core X R U G H B) (m : Modules X R U G S Y)

def install : System (R := R) (G := G) (U := U) X (Slots H S) (Slots B Y) where
  params u := Fin.cases (motive := fun i => ProbComp (Slots H S i))
    (k.setup u) (fun p => (m p).setup u)
  prove u pk := Fin.cases (motive := fun i => Slots H S i → X.Inputs G i →
      (Fin (X.arity i) → F × R) → X.Secret i → ProbComp (Slots B Y i))
    (fun s z o a => k.prove u s (pk,z) (o,a))
    (fun p s z o a => (m p).prove u s z (o,a))
  check u pk := Fin.cases (motive := fun i => Slots H S i → X.Inputs G i → Slots B Y i → Prop)
    (fun s z => k.check u s (pk,z)) (fun p => (m p).check u)

def installSim : Simulator (G := G) (U := U) X (Slots H S) (Slots B Y) where
  params u := Fin.cases (motive := fun i => ProbComp (Slots H S i))
    (k.simSetup u) (fun p => (m p).simSetup u)
  prove u pk := Fin.cases (motive := fun i =>
    Slots H S i → X.Inputs G i → ProbComp (Slots B Y i))
    (fun s z => k.simulate u s (pk,z)) (fun p => (m p).simulate u)

/-- One authenticator may replace another, with a verifier context
computed for the new registration. The module predicates are unchanged. -/
def replace (verify : PK' → (Fin L → F) → A' → Prop) (ctx : Context) :
    Request F PK' A' Context L N P :=
  ⟨ctx,verify,X.revealed,X.committed,X.width,X.select,X.Aux,X.predicate,
    X.unique,X.distinct,X.disjoint,X.subset⟩

def issue (verify : PK' → (Fin L → F) → A' → Prop) (ctx : Context)
    (w : X.Witness) (a : A') : (replace X verify ctx).Witness :=
  ⟨w.messages,a,w.aux⟩

theorem issued {pk : PK} (w : X.Witness) (old : X.Valid pk w)
    (verify : PK' → (Fin L → F) → A' → Prop) (ctx : Context) {pk' : PK'} {a : A'}
    (signed : verify pk' w.messages a) :
    (replace X verify ctx).Valid pk' (issue X verify ctx w a) := ⟨signed,old.2⟩

def Component.Laws {Input Private Params Proof : Type}
    (j : Component U Input Private Params Proof) (u : U) (x : Input) (w : Private)
    (ε δ : ℝ≥0∞) : Prop :=
  let real := packet (j.setup u) (fun a => j.prove u a x w)
  let sim := packet (j.simSetup u) (fun a => j.simulate u a x)
  Pr{let z ← real}[¬ j.check u z.1 x z.2] ≤ ε ∧ distance real sim ≤ δ

/-- All module-specific inputs are visible here. A new context is
permitted only within the set of supported contexts. -/
def ModuleLaws (contexts : Context → Prop) (ε δ : Fin P → ℝ≥0∞) : Prop :=
  ∀ u ∈ support c.setup, ∀ ctx, contexts ctx → ∀ p v op a,
    (∀ j, v (X.select p j) = c.apply u (op j).1 (op j).2) →
    X.predicate p (List.ofFn fun j => (op j).1) a →
    (m p).Laws u ((ctx,v),v ∘ X.select p) (op,a) (ε p) (δ p)

def AuthLaws (pk : PK) (e d : ℝ≥0∞) : Prop :=
  ∀ u ∈ support c.setup, ∀ v op a, Local X c u pk 0 v op a →
    k.Laws u (pk,X.publicInput 0 v) (op,a) e d

theorem moduleLaws_unchanged
    (verify : PK' → (Fin L → F) → A' → Prop) (ctx : Context)
    (contexts : Context → Prop) (ε δ : Fin P → ℝ≥0∞) :
    ModuleLaws (replace X verify ctx) c m contexts ε δ ↔ ModuleLaws X c m contexts ε δ := Iff.rfl

theorem localLaws
    (pk : PK) (e d : ℝ≥0∞) (contexts : Context → Prop) (ε δ : Fin P → ℝ≥0∞)
    (hctx : contexts X.context) (main : AuthLaws X c k pk e d)
    (other : ModuleLaws X c m contexts ε δ) :
    ∀ u ∈ support c.setup,
    LocalCompleteness X c (install X k m) u pk (Fin.cons e ε) ∧
    LocalPrivacy X c (install X k m) (installSim X k m) u pk (Fin.cons d δ) := by
  intro u hu
  constructor
  · intro i v op a h
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero]; exact (main u hu v op a h).1
    | succ p =>
      rw [Fin.cons_succ]
      exact (other u hu _ hctx p v op a h.1 h.2).1
  · intro i v op a h
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero]; exact (main u hu v op a h).2
    | succ p =>
      rw [Fin.cons_succ]
      exact (other u hu _ hctx p v op a h.1 h.2).2

theorem installedGuarantees
    (pk : PK) (e d : ℝ≥0∞) (contexts : Context → Prop) (ε δ : Fin P → ℝ≥0∞)
    (hctx : contexts X.context) (main : AuthLaws X c k pk e d)
    (other : ModuleLaws X c m contexts ε δ)
    (η : Fin N → ℝ≥0∞)
    (hide : ∀ a ∈ support c.setup, ∀ i : Fin N, ∀ v : F,
      distance (c.apply a v <$> c.coins a) (c.dummy a) ≤ η i)
    (w : X.Witness) (valid : X.Valid pk w) :
    let real := present X c (install X k m) pk w
    Pr{let z ← real}[¬ accepted X (install X k m) z.1 pk z.2] ≤ e + ∑ p, ε p ∧
    distance real (simulate X c (installSim X k m) pk) ≤ (d + ∑ p, δ p) + ∑ j, η j := by
  have law := localLaws X c k m pk e d contexts ε δ hctx main other
  have ok := completeness X c (install X k m) pk _ (fun u hu => (law u hu).1) w valid
  have priv := privacy X c (install X k m) (installSim X k m) pk _ η
    (fun u hu => (law u hu).2) hide w valid
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ] at ok priv
  exact ⟨ok,priv⟩

/-- The old module theorem applies to a reissued vector. The caller
must establish the actual context for the new issuer, a new credential
and the two local guarantees of the replacement core. -/
theorem replacement
    (verify : PK' → (Fin L → F) → A' → Prop)
    (makeContext : PK' → Context) (pk' : PK')
    (k' : Core (replace X verify (makeContext pk')) R U G H B)
    (e d : ℝ≥0∞) (contexts : Context → Prop) (ε δ : Fin P → ℝ≥0∞)
    (allowed : contexts (makeContext pk'))
    (main : AuthLaws (replace X verify (makeContext pk')) c k' pk' e d)
    (other : ModuleLaws X c m contexts ε δ)
    (η : Fin N → ℝ≥0∞)
    (hide : ∀ a ∈ support c.setup, ∀ i : Fin N, ∀ v : F,
      distance (c.apply a v <$> c.coins a) (c.dummy a) ≤ η i)
    {pk : PK} (w : X.Witness) (valid : X.Valid pk w)
    (a : A') (signed : verify pk' w.messages a) :
    let D := replace X verify (makeContext pk')
    let real := present D c (install D k' m) pk' (issue X verify (makeContext pk') w a)
    Pr{let z ← real}[¬ accepted D (install D k' m) z.1 pk' z.2] ≤ e + ∑ p, ε p ∧
    distance real (simulate D c (installSim D k' m) pk') ≤ (d + ∑ p, δ p) + ∑ j, η j :=
  installedGuarantees (replace X verify (makeContext pk')) c k' m pk' e d contexts ε δ
    allowed main other η hide _ (issued X w valid verify (makeContext pk') signed)

end Socket.Credential.Disclosure.Abstract
