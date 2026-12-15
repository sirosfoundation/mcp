-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedStateRate
import Socket.Credential.TypedBitFamily
import Socket.Credential.TypedPublicFamily

/-! # Logged attribution from a uniform family of local bit proofs

Readers, binding programs and issuer clients must be eligible as
whole algorithms. In particular the state implementation must work
across security levels and public role choices. No fixed choice of
one public setup is used to discharge that premise. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.ByRole.Series

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star Filter

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq Point.msgEq
open Individual.BitTape (Bits)
open PrefixView.Series (Schemes Clients Attacks)
open UniformBits.Series (Policy Answers Policies)

variable (d : ℕ → Description)
    (i : Schemes d) (p : Clients d i)
    (g : ∀ n : ℕ, Draws (d n)) {l : ℕ → ℕ}
    (w : ∀ n, Params (d n) → Bits (l n) → Visible (d n) (i n) (p n))
local notation "x" => (Family.args d)

def sizes (l : ℕ → ℕ) : Policies d := fun n j => (g n).length j + l n

noncomputable def project : UniformBits.Series.Local d (sizes d g l) :=
  fun n => algorithm (d n) (i n) (p n) (g n) (w n)

abbrev Evaluation := ∀ n, VisibleReaders (d n) (i n) (p n)
variable (r : Answers d (sizes d g l)) (u : Evaluation d i p)

def Implements : Prop :=
  ∀ n, ByRole.Implements (d n) (i n) (p n) (g n) (w n) (r n) (u n)

noncomputable def listeners : PrefixView.Series.Readers d i p :=
  fun n => stateReader (d n) (i n) (p n) (u n)

noncomputable def binding : Sequence.Reporters x :=
  fun n => stateBinder (d n) (i n) (p n) (w n) (u n)

noncomputable def sampling : Sequence.Rates x :=
  fun n => publicError (d n) (g n)

noncomputable def adjustment : ℕ → ℝ≥0∞ :=
  fun n => stateCost (d n) (i n) (p n) (Conditional.Given.distribution (w n))

variable (a : Policy d) (ok : PrefixView.Series.Readers d i p → Prop) (permitted : Attacks d → Prop)

structure Closure : Prop where
  client : a.localClient _ (project d i p g w)
  translate : ∀ r, a.read _ (project d i p g w) r → ∃ u,
    Implements d i p g w r u ∧ ok (listeners d i p u) ∧ a.bind (binding d i p w u)
  signature : ∀ e, ok e → permitted (PrefixView.Series.attack d i p e)

theorem composition
    (poly : Cslib.PolynomiallyBounded fun n => (d n).P+1)
    (close : Closure d i p g w a ok permitted)
    (proofs : UniformBits.Series.RandomRole d a)
    (binds : UniformBits.Series.Secure d a)
    (small : negligible (Sequence.mean x (sampling d g)))
    (state : negligible (adjustment d i p w))
    (issuer : PrefixView.Series.Secure d i permitted)
    (s : ℕ → ℕ)
    (cap : ∀ n pk h, IsQueryBoundP ((p n).before pk h)
      (fun z => z.isRight = true) (s n)) :
    ∃ e : PrefixView.Series.Readers d i p, ok e ∧
      (∀ n, Prod.fst <$> PrefixView.audit (d n) (i n) (p n) (e n) =ᵈ
        play (d n) (i n) (p n)) ∧
      (negligible fun n => PrefixView.failure (d n) (i n) (p n) (e n)) ∧
      (negligible fun n => win (d n) (i n) (p n)) ∧
      ∀ n pk, IsQueryBoundP (PrefixView.Series.attack d i p e n pk)
        (fun z => z.isRight = true) (s n) := by
  obtain ⟨r,hr,low⟩ := proofs _ _ close.client
  obtain ⟨u,implemented,allowed,bindingOk⟩ := close.translate r hr
  have setup := Sequence.sum_small x poly _ small
  have bound := ((((low.polynomiallyBounded_mul poly).add setup).add
    (binds _ bindingOk)).add state).add (issuer _ (close.signature _ allowed))
  let e := listeners d i p u
  have missed : negligible fun n => PrefixView.failure (d n) (i n) (p n) (e n) :=
    negligible_of_eventuallyLE
      (Eventually.of_forall (fun n =>
        rate (d n) (i n) (p n) (g n) (w n) (r n) (u n) (implemented n))) bound
  refine ⟨e,allowed,fun n => PrefixView.marginal _ _ _ _,missed,
    negligible_of_eventuallyLE
      (Eventually.of_forall (fun n => PrefixView.noRecord _ _ _ (e n))) missed,?_⟩
  intro n
  exact calls _ _ _ _ _ (cap n)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.ByRole.Series
