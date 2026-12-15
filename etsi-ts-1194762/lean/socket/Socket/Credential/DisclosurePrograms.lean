-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.DisclosureRequest

/-! # Present and verify for one credential and many relations

All entries see the identical typed context (verifier context and
complete commitment vector). The core gets all committed openings.
Each other component gets only its ordered subset of openings and its
own auxiliary witness. The finite family may be heterogeneous.

Components make independent local draws given the shared preparation.
A local package can include its independently generated public parameters.
The bounds are conditional on the corresponding local hypotheses. -/

namespace Socket.Credential.Disclosure.Request

open Independent OracleComp OracleSpec ENNReal

variable {F G PK Cred Context : Type} {L N P : ℕ} (X : Request F PK Cred Context L N P)

/-- Entry zero is the signature scheme's committed disclosure proof. -/
def arity : Fin (P+1) → ℕ := Fin.cases N X.width

def columns : ∀ i, Fin (X.arity i) → Fin N :=
  Fin.cases (motive := fun i => Fin (X.arity i) → Fin N) id X.select

def Secret : Fin (P+1) → Type := Fin.cases ((Fin L → F) × Cred) X.Aux

def secrets (w : X.Witness) : ∀ i, X.Secret i :=
  Fin.cases (motive := fun i => X.Secret i) (w.messages,w.credential) w.aux

/-- The extra relation at each role, in addition to opening its view. -/
def condition (pk : PK) : ∀ i, (Fin (X.arity i) → F × F) → X.Secret i → Prop :=
  Fin.cases (motive := fun i => (Fin (X.arity i) → F × F) → X.Secret i → Prop)
    (fun op u => X.verify pk u.1 u.2 ∧ (∀ a ∈ X.revealed, u.1 a.1 = a.2) ∧
      ∀ j, (op j).1 = u.1 (X.committed j))
    (fun p op a => X.predicate p (List.ofFn fun j => (op j).1) a)

abbrev Inputs (G : Type) (i : Fin (P+1)) :=
  (Context × (Fin N → G)) × (Fin (X.arity i) → G)

def publicInput (i : Fin (P+1)) (C : Fin N → G) : X.Inputs G i :=
  ((X.context,C),C ∘ X.columns i)

def localOpenings (w : X.Witness) (r : Fin N → F) (i : Fin (P+1)) (j : Fin (X.arity i)) : F × F :=
  (w.messages (X.committed (X.columns i j)), r (X.columns i j))

variable [Field F] [AddCommGroup G] [Module F G]

def Local (pg : PedGens G) (pk : PK) (i : Fin (P+1)) (C : Fin N → G)
    (op : Fin (X.arity i) → F × F) (u : X.Secret i) : Prop :=
  (∀ j, Opens pg ((X.publicInput i C).2 j) (op j)) ∧ X.condition pk i op u

theorem valid_local (pg : PedGens G) (pk : PK) (w : X.Witness) (h : X.Valid pk w)
    (r : Fin N → F) (i : Fin (P+1)) :
    X.Local pg pk i (commitments pg (w.messages ∘ X.committed) r)
      (X.localOpenings w r i) (X.secrets w i) := by
  refine ⟨fun _ => rfl,?_⟩
  cases i using Fin.cases with
  | zero => exact ⟨h.1,h.2.1,fun _ => rfl⟩
  | succ p => exact h.2.2 p

variable (G) (Y : Fin (P+1) → Type)

/-- The only shared test on the first messages is public. -/
structure Protocol where
  gate : PedGens G → PK → (Fin N → G) → Bool
  produce : (i : Fin (P+1)) → PedGens G → PK → X.Inputs G i →
    (Fin (X.arity i) → F × F) → X.Secret i → ProbComp (Y i)
  check : (i : Fin (P+1)) → PedGens G → PK → X.Inputs G i → Y i → Prop

abbrev Simulator := (i : Fin (P+1)) → PedGens G → PK → X.Inputs G i → ProbComp (Y i)

namespace Protocol
variable {X G Y} (A : X.Protocol G Y) (pg : PedGens G) (pk : PK)

/-- The general product lemma transports the whole public vector as
context. Restriction to local openings takes place at the next line. -/
def layout : Layout G N (P+1) := ⟨fun _ => N, fun _ => id, A.gate pg pk⟩

def localProver : (A.layout pg pk).Honest F X.Secret Y :=
  fun i C op u => A.produce i pg pk (X.publicInput i C) (op ∘ X.columns i) u

def localVerifier : (A.layout pg pk).Verifier Y :=
  fun i C => A.check i pg pk (X.publicInput i C)

def localSimulator (sim : X.Simulator G Y) : (A.layout pg pk).Sim Y :=
  fun i C => sim i pg pk (X.publicInput i C)

def accepts := (A.layout pg pk).verified (A.localVerifier pg pk)

variable [SampleableType F]

def present (w : X.Witness) :=
  (A.layout pg pk).present pg (A.localProver pg pk) (w.messages ∘ X.committed) (X.secrets w)

def simulate (sim : X.Simulator G Y) :=
  (A.layout pg pk).simulate (F := F) pg (A.localSimulator pg pk sim)

/-- One family of local simulators, fixed before quantifying any valid
credential. The shared commitment sampler needs no issuer secret. -/
theorem privacy (onto : Function.Surjective fun a : F => a • pg.Y1)
    (sim : X.Simulator G Y) (ε : Fin (P+1) → ℝ≥0∞)
    (each : ∀ i C op u, A.gate pg pk C = true → X.Local pg pk i C op u →
      distance (A.produce i pg pk (X.publicInput i C) op u)
        (sim i pg pk (X.publicInput i C)) ≤ ε i) :
    ∀ w, X.Valid pk w → distance (A.present pg pk w) (A.simulate pg pk sim) ≤ ∑ i, ε i := by
  intro w h
  refine (A.layout pg pk).statisticalSimulation pg onto (A.localProver pg pk)
    (A.localSimulator pg pk sim) _ (X.secrets w) ε ?_
  exact fun r ok i => each i _ _ _ ok (X.valid_local pg pk w h r i)

theorem completeness (ε : Fin (P+1) → ℝ≥0∞)
    (each : ∀ i C op u, A.gate pg pk C = true → X.Local pg pk i C op u →
      Pr{let y ← A.produce i pg pk (X.publicInput i C) op u}[
        ¬ A.check i pg pk (X.publicInput i C) y] ≤ ε i) (w : X.Witness) (h : X.Valid pk w) :
    Pr{let t ← A.present pg pk w}[¬ A.accepts pg pk t] ≤
      Pr{let r ← ($ᵗ (Fin N → F) : ProbComp _)}[
        A.gate pg pk (commitments pg (w.messages ∘ X.committed) r) = false] + ∑ i, ε i := by
  refine (A.layout pg pk).boundedCompleteness pg (A.localProver pg pk)
    (A.localVerifier pg pk) _ (X.secrets w) ε ?_
  exact fun r ok i => each i _ _ _ ok (X.valid_local pg pk w h r i)

theorem perfect (gate : ∀ C, A.gate pg pk C = true)
    (each : ∀ i C op u, X.Local pg pk i C op u →
      Pr{let y ← A.produce i pg pk (X.publicInput i C) op u}[
        A.check i pg pk (X.publicInput i C) y] = 1) (w : X.Witness) (h : X.Valid pk w) :
    Pr{let t ← A.present pg pk w}[A.accepts pg pk t] = 1 := by
  refine (A.layout pg pk).perfectCompleteness pg (A.localProver pg pk)
    (A.localVerifier pg pk) _ (X.secrets w) (fun _ => gate _) ?_
  exact fun r i => each i _ _ _ (X.valid_local pg pk w h r i)

end Protocol
end Socket.Credential.Disclosure.Request
