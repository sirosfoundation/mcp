-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.IssuancePrefix
import Socket.Credential.LocalParameters

/-! # Guarded projections under actual pre-request issuance

Every local experiment uses the same public setup, the same stateful
signer experiment and the fresh nonce after issuance. The verifier
computes its typed request from the issuer public key, verifier nonce
and prover's public claim. Neither the primitive authentication test
nor the issuance policy can be chosen by the presentation.

This is conditional on the projected local errors in precisely these
experiments with issuance. A theorem without signing access is not
silently used against a prover with signing access. -/

namespace Socket.Credential.Disclosure.Abstract.Issuance

open OracleComp OracleSpec ENNReal Independent

variable {F R U G Raw Context T State A B Nonce Claim PK Auth : Type}
  {L N P : ℕ} {S Y : Fin (P+1) → Type} {I : Scheme F L}

structure Layout (F R U G Raw PK Auth Context Nonce Claim : Type)
    (L N : ℕ) (S Y : Fin (P+1) → Type) where
  policy : Policy F PK Raw L
  verify : PK → (Fin L → F) → Auth → Prop
  params : U → ∀ i, ProbComp (S i)
  nonce : ProbComp Nonce
  request : PK → Nonce → Claim → Request F PK Auth Context L N P
  rules : ∀ pk n x, Requirements (request pk n x) policy
  authFixed : ∀ pk n x, (request pk n x).verify pk = verify pk
  checks : ∀ pk n x, System (R := R) (G := G) (U := U) (request pk n x) S Y
  sameSetup : ∀ pk n x, (checks pk n x).params = params

abbrev Environment (U : Type) (S : Fin (P+1) → Type) := U × (∀ i, S i)
abbrev Data (PK U T Nonce : Type) (S : Fin (P+1) → Type) :=
  PK × Environment U S × T × Nonce

structure Wallet (Raw A B U PK T G Nonce Claim : Type) (L N : ℕ) (S Y : Fin (P+1) → Type) where
  before : PK → Environment U S → OracleComp (Prefix Raw A B L) T
  after : Data PK U T Nonce S → Claim × (Fin N → G) × (∀ i, Y i)

variable (d : Layout F R U G Raw I.Public I.Auth Context Nonce Claim L N S Y)
  (c : Commitment F R U G) (j : Machine I A B State)
  (b : Wallet Raw A B U I.Public T G Nonce Claim L N S Y)

local notation "Input" => Data I.Public U T Nonce S
local notation "Log" => List (Record Raw L)
local notation "Base" => I.Key × Log × Input

def active (z : Input) := d.request z.1 z.2.2.2 (b.after z).1

def parameters : ProbComp (Environment U S) := do
  let u ← c.setup
  Prod.mk u <$> packages (d.params u)

def accepts (z : Input) : Prop :=
  let out := b.after z
  accepted (active d b z) (d.checks z.1 z.2.2.2 out.1) z.2.1.1 z.1
    (out.2.1,zip z.2.1.2 out.2.2)

noncomputable def original : ProbComp Base := do
  let k ← trace (parameters d c) j d.policy b.before
  let n ← d.nonce
  pure (k.1,k.2.2.2,I.pk k.1,k.2.1,k.2.2.1,n)

theorem origin {z} (h : z ∈ support (original d c j b)) :
    z.2.2.1 = I.pk z.1 ∧ ∀ m ∈ z.2.1, d.policy.allows z.2.2.1 m = true ∧
      ∃ before sig, (j.call z.1 before (d.policy.code m)).1 = some sig := by
  simp only [original,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
  obtain ⟨k,hk,n,_,rfl⟩ := h
  exact ⟨rfl,trace_genuine _ _ _ _ hk⟩

abbrev LocalReader (i : Fin (P+1)) :=
  ∀ z : Input, ProbComp (Option (Evidence (active d b z) R i))

abbrev Readers := ∀ i : Fin (P+1), LocalReader d b i

variable (e : Readers d b)

abbrev Full := Σ z : Base, Readings (active d b z.2.2) R

noncomputable def joint : ProbComp (Full d b) := do
  let z ← original d c j b
  Sigma.mk z <$> packages (fun i => e i z.2.2)

noncomputable def trial (i : Fin (P+1)) (r : LocalReader d b i) :
    ProbComp (Σ z : Base, Option (Evidence (active d b z.2.2) R i)) := do
  let z ← original d c j b
  Sigma.mk z <$> r z.2.2

def Miss (i : Fin (P+1)) (z : Input) (o : Option (Evidence (active d b z) R i)) : Prop :=
  let out := b.after z
  let X := active d b z
  let f := d.checks z.1 z.2.2.2 out.1
  Abstract.checks X f z.2.1.1 z.1 i (z.2.1.2 i) out.2.1 (out.2.2 i) ∧
    ¬ Guarded X c d.policy (d.rules z.1 z.2.2.2 out.1) z.2.1.1 z.1 out.2.1 i o

noncomputable def localError (i : Fin (P+1)) (r : LocalReader d b i) : ℝ≥0∞ :=
  Pr{let z ← trial d c j b i r}[Miss d c b i z.1.2.2 z.2]

theorem retained :
    Sigma.fst <$> joint d c j b e =ᵈ original d c j b := by
  rw [joint,map_bind]
  refine EvalDistEq.trans (my := original d c j b >>= pure) ?_ (by simp)
  refine EvalDistEq.bind_right _ fun z => ?_
  rw [Functor.map_map,map_eq_bind_pure_comp]
  simp only [Function.comp_def]
  exact EvalDistEq.bind_const _ _

theorem projected (i : Fin (P+1)) :
    (fun z => (⟨z.1,z.2 i⟩ : Σ z : Base, Option (Evidence (active d b z.2.2) R i))) <$>
      joint d c j b e =ᵈ trial d c j b i (e i) := by
  rw [joint,trial,map_bind]
  refine EvalDistEq.bind_right _ fun z => ?_
  have h := (packages_marginal (fun i => e i z.2.2) i).map
    (Sigma.mk (β := fun x : Base => Option (Evidence (active d b x.2.2) R i)) z)
  rw [Functor.map_map] at h ⊢
  exact h

theorem errors :
    Pr{let z ← joint d c j b e}[∃ i, Miss d c b i z.1.2.2 (z.2 i)] ≤
      ∑ i, localError d c j b i (e i) := by
  refine (prEvent_exists_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  unfold localError
  rw [← (projected d c j b e i).prEvent_eq,prEvent_map]

end Socket.Credential.Disclosure.Abstract.Issuance
