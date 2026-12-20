-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedPublicComposition

/-! # Issued knowledge for a uniform family of credential systems

Closure concerns entire algorithms before the security parameter and
role are chosen. Signature security is a separate hypothesis about the
public signing game. The theorem does not posit a negligible advantage
for failure of the joint game. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.PrefixView.Series

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star Filter

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable (d : ℕ → Description)
attribute [local instance] Description.msgEq Point.msgEq

abbrev Schemes := ∀ n : ℕ, Issuer (d n)
variable (i : Schemes d)

abbrev Clients := ∀ n : ℕ, Wallet (d n) (i n)
variable (p : Clients d i)

abbrev Views := ∀ n, Exposure (d n) (i n) (p n)
abbrev Readers := ∀ n, Reader (d n) (i n) (p n)

abbrev Attacks := ∀ n : ℕ, (d n).PK →
  OracleComp (Issuance.Signer (d n).F (d n).A Unit (d n).L)
    (Option (Values (d n) × (d n).A))

variable (v : Views d i p)
local notation "x" => (Family.args d)

def writer : Sequence.Writers x (fun n => (v n).Seed) :=
  fun n => client (d n) (i n) (p n) (v n)

local notation "w" => (writer d i p v)
abbrev Locals := Sequence.LocalReaders x (Sequence.block x (fun n => (v n).Seed))

def recover (r : Locals d i p v) : Readers d i p :=
  fun n => joint (d n) (i n) (p n) (v n) (r n)

noncomputable def attack (e : Readers d i p) : Attacks d :=
  fun n => forger (d n) (i n) (p n) (core (d n) (i n) (p n) (e n))

variable (a : Sequence.Policy (Family.args d)) (ok : Readers d i p → Prop) (permitted : Attacks d → Prop)

def Secure : Prop :=
  ∀ g, permitted g → negligible fun n =>
    Pr{let z ← Pair.machineTrial (signer (d n) (i n)) (g n)}[forgery (d n) (i n) z]

structure Closure : Prop where
  projected : a.localClient _ (Sequence.project x w)
  extract : ∀ r, a.read _ (Sequence.project x w) r → ok (recover d i p v r)
  reporter : ∀ r, a.read _ (Sequence.project x w) r → a.bind (Sequence.report x w r)
  signature : ∀ e, ok e → permitted (attack d i p e)

theorem quantitative (r : Locals d i p v) (n : ℕ) :
    let b := w n
    let pt := x n
    let e := recover d i p v r n
    failure (d n) (i n) (p n) e ≤
      ((pt.P+1 : ℕ) : ℝ≥0∞) * pt.advantage (pt.split b) (r n) +
      pt.breaks (pt.report b (r n)) +
      Issue.advantage (d n) (i n) (p n) (core (d n) (i n) (p n) e) := by
  dsimp only
  erw [Point.average (x n) ((x n).split (w n)) (r n)]
  refine (loss _ _ _ _).trans (add_le_add ?_ le_rfl)
  exact error (d n) (i n) (p n) (v n) (r n)

theorem composition
    (poly : Cslib.PolynomiallyBounded fun n => (d n).P+1)
    (close : Closure d i p v a ok permitted)
    (localProofs : Sequence.RandomRole x a)
    (binding : Sequence.Secure x a)
    (unforge : Secure d i permitted) :
    ∃ e : Readers d i p, ok e ∧
      (∀ n, Prod.fst <$> audit (d n) (i n) (p n) (e n) =ᵈ play (d n) (i n) (p n)) ∧
      (negligible fun n => failure (d n) (i n) (p n) (e n)) ∧
      (negligible fun n => win (d n) (i n) (p n)) := by
  obtain ⟨r,hr,small⟩ := localProofs _ _ close.projected
  have bind := binding _ (close.reporter r hr)
  have he := close.extract r hr
  have signature := unforge _ (close.signature _ he)
  let e := recover d i p v r
  have bound : negligible fun n => failure (d n) (i n) (p n) (e n) :=
    negligible_of_eventuallyLE
      (Eventually.of_forall (quantitative d i p v r))
      (((small.polynomiallyBounded_mul poly).add bind).add signature)
  exact ⟨e,he,fun n => marginal _ _ _ _,bound,
    negligible_of_eventuallyLE (Eventually.of_forall (fun n => noRecord _ _ _ (e n))) bound⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.PrefixView.Series
