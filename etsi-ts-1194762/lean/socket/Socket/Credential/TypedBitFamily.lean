-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedBitComposition

/-! # Uniform-bit knowledge for a growing number of typed predicates

Each role sees one public parameter and one uniform string. Costs of
reconstructing public setup randomness are allowed and averaged over
roles. Eligibility and uniformity refer to whole families. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.UniformBits

open Independent OracleComp OracleSpec ENNReal MeasureTheory Filter

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Individual.BitTape
attribute [local instance] Description.msgEq Point.msgEq

namespace Series

variable (d : ℕ → Description)
local notation "x" => (Family.args d)

abbrev Policies := ∀ n : ℕ, (x n).Index → ℕ
abbrev Codes := ∀ n : ℕ, Raw.Codes (x n)
abbrev Clients (n : ℕ → ℕ) := ∀ l, Raw.Prover (x l) (n l)
abbrev Responses (n : ℕ → ℕ) :=
  ∀ l, Output (Raw.Params (x l)) (Witness (d l)) (n l)
abbrev Local (q : Policies d) := ∀ l j,
  Algorithm ((x l).S j) ((x l).U × (x l).X j) ((x l).Y j) (q l j)
abbrev Answers (q : Policies d) := ∀ l j, Output ((x l).S j) ((x l).W j) (q l j)

structure Policy where
  joint : ∀ n, Clients d n → Prop
  localClient : ∀ q, Local d q → Prop
  extract : ∀ n, Clients d n → Responses d n → Prop
  read : ∀ q, Local d q → Answers d q → Prop
  bind : Sequence.Reporters x → Prop

variable (k : Codes d)

def sizes (n : ℕ → ℕ) : Policies d := fun l j => (k l j).length + n l

variable {n : ℕ → ℕ} (p : Clients d n)

def projected : Local d (sizes d k n) := fun l => Raw.localProgram (x l) (k l) (p l)

variable (r : Answers d (sizes d k n))

def out : Responses d n :=
  fun l => strip (d l) (Raw.recover (x l) (k l) (p l) (r l))

def report : Sequence.Reporters x :=
  fun l => Raw.report (x l) (k l) (p l) (r l)

noncomputable def localAdv {q : Policies d} (b : Local d q) (e : Answers d q) (l : ℕ) :=
  (x l).advantage (D := fun j => Bits (q l j)) (fun j => prover (b l j))
    (fun j => extractor (e l j))

noncomputable def fees : Sequence.Rates x :=
  fun l => Raw.cost (x l) (k l)

theorem pointwise (l : ℕ) :
    (d l).task.error (pure ()) (prover (p l)) (extractor (out d k p r l)) ≤
      (((d l).P+1 : ℕ) : ℝ≥0∞) * localAdv d (projected d k p) r l +
      (∑ j, fees d k l j) + (x l).breaks (report d k p r l) := by
  refine (loss (d l) (p l) _).trans ?_
  unfold localAdv
  erw [Point.average (x l) (D := fun j => Bits (sizes d k n l j))
    (fun j => prover (projected d k p l j)) (fun j => extractor (r l j))]
  exact Raw.bound (x l) (k l) (p l) (r l)

variable (a : Policy d)

structure Closure : Prop where
  project : ∀ n b, a.joint n b → a.localClient _ (projected d k b)
  extract : ∀ n b, a.joint n b → ∀ e, a.read _ (projected d k b) e → a.extract n b (out d k b e)
  binding : ∀ n b, a.joint n b → ∀ e, a.read _ (projected d k b) e → a.bind (report d k b e)

def RandomRole : Prop :=
  ∀ q b, a.localClient q b → ∃ e, a.read q b e ∧ negligible (localAdv d b e)

def Secure : Prop :=
  ∀ g, a.bind g → negligible fun l => (x l).breaks (g l)

def Knowledge : Prop :=
  ∀ n b, a.joint n b → ∃ e, a.extract n b e ∧
    negligible fun l => (d l).task.error (pure ()) (prover (b l)) (extractor (e l))

theorem knowledge
    (poly : Cslib.PolynomiallyBounded fun l => (d l).P+1)
    (close : Closure d k a)
    (localProofs : RandomRole d a) (secure : Secure d a)
    (small : negligible (Sequence.mean x (fees d k))) :
    Knowledge d a := by
  intro n b hb
  obtain ⟨e,he,low⟩ := localProofs _ _ (close.project n b hb)
  refine ⟨_,close.extract n b hb e he,?_⟩
  have setup := Sequence.sum_small x poly _ small
  have binding := secure _ (close.binding n b hb e he)
  exact negligible_of_eventuallyLE
    (Eventually.of_forall (pointwise d k b e))
    (((low.polynomiallyBounded_mul poly).add setup).add binding)

theorem composition
    (poly : Cslib.PolynomiallyBounded fun l => (d l).P+1)
    (close : Closure d k a)
    (localProofs : RandomRole d a)
    (secure : Secure d a)
    (small : negligible (Sequence.mean x (fees d k)))
    (hide : ∀ l, (d l).c.PublicHiding)
    (h : ∀ l j, ((x l).methods j).proof.Complete)
    (δ : Sequence.Rates x) (sim : negligible (Sequence.mean x δ))
    (priv : ∀ l j, ((x l).methods j).proof.Private (δ l j)) :
    Family.Perfect d ∧ Knowledge d a ∧ Family.Statistical d := by
  have ok := Sequence.complete x h
  obtain ⟨err,low,view⟩ := Sequence.statistical x poly δ sim priv hide
  exact ⟨fun l => perfect (d l).c (d l).verify (d l).phi
      (d l).core (d l).plugins (d l).dummy (ok l),
    knowledge d k a poly close localProofs secure small,
    err,low,fun l => private_view (d l).c (d l).verify
      (d l).phi (d l).core (d l).plugins (d l).dummy _ (view l)⟩

end Series

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.UniformBits
