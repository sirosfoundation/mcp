-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedFullFamily
import Socket.Credential.TypedStatisticalSetup

/-! # Allow statistical hiding and honest failures in the typed family

The distribution of the real issuance game is retained. The
honest proof experiment is conditional on a true witness. It
does not assert that a credential is issued successfully. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.ByRole.Series

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star Filter

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq Point.msgEq
open Individual.BitTape (Bits)
open PrefixView.Series (Schemes Clients Readers Attacks)
open UniformBits.Series (Policy Answers Local Policies)

variable (d : ℕ → Description)
    (i : Schemes d) (p : Clients d i)
    (h : UniformBits.Series.Codes d) {l : ℕ → ℕ}
    (w : ∀ n, Params (d n) → Bits (l n) → Visible (d n) (i n) (p n))
local notation "x" => (Family.args d)


/-- Honest reliability permits nonzero local failure instead of
requiring perfect completeness. -/
def Reliable : Prop :=
  ∃ η, negligible η ∧ ∀ n, (d n).protocol.Failure (η n)

theorem directFailure (q : Description) (η : ℝ≥0∞)
    (h : q.point.system.Failure η) : q.protocol.Failure η := by
  rintro ⟨⟩ ⟨z,pk⟩ v good
  unfold Description.protocol
  rw [honest_eq]
  have ok : (q.point.whole.request z).Valid pk (Typed.attach q.c q.verify q.phi q.core q.plugins z v).2 :=
    good
  have H := h () (z,pk) (Typed.attach q.c q.verify q.phi q.core q.plugins z v)
    ⟨_,rfl,ok⟩
  simp only [game,← verification q.c q.verify q.phi q.core q.plugins]
  exact H

theorem reliable (poly : Cslib.PolynomiallyBounded fun n => (d n).P+1)
    (η : Sequence.Rates x) (small : negligible (Sequence.mean x η))
    (h : ∀ n j, ((x n).methods j).proof.Failure (η n j)) :
    Reliable d := by
  obtain ⟨f,s,each⟩ := Sequence.reliable x poly η small h
  exact ⟨f,s,fun n => directFailure (d n) (f n) (each n)⟩

variable (a : Policy d)
    (ok : PrefixView.Series.Readers d i p → Prop) (permitted : Attacks d → Prop)

/-- Leaves both honest reliability and simulation statistical. The
hidden-value hypothesis ranges only over actual positions in true
statements. All security assumptions are on the indicated uniform
families of projected programs, including the issuance reduction. -/
theorem statisticalComposition
    (poly : Cslib.PolynomiallyBounded fun n => (d n).P+1)
    (project : UniformBits.Series.Closure d h a)
    (close : Closure d i p (fromCodes d h) w a ok permitted)
    (proofs : UniformBits.Series.RandomRole d a)
    (binds : UniformBits.Series.Secure d a)
    (small : negligible (Sequence.mean x (UniformBits.Series.fees d h)))
    (state : negligible (adjustment d i p w))
    (issuer : PrefixView.Series.Secure d i permitted)
    (width : Cslib.PolynomiallyBounded fun n => (d n).N)
    (hide : Hiding.Series.One d)
    (η : Sequence.Rates x) (rare : negligible (Sequence.mean x η))
    (hcomplete : ∀ n j, ((x n).methods j).proof.Failure (η n j))
    (δ : Sequence.Rates x) (sim : negligible (Sequence.mean x δ))
    (priv : ∀ n j, ((x n).methods j).proof.Private (δ n j))
    (s : ℕ → ℕ)
    (cap : ∀ n pk u, IsQueryBoundP ((p n).before pk u)
      (fun z => z.isRight = true) (s n)) :
    Reliable d ∧ UniformBits.Series.Knowledge d a ∧ Family.Statistical d ∧
    ∃ e : PrefixView.Series.Readers d i p, ok e ∧
      (∀ n, Prod.fst <$> PrefixView.audit (d n) (i n) (p n) (e n) =ᵈ
        play (d n) (i n) (p n)) ∧
      (negligible fun n => PrefixView.failure (d n) (i n) (p n) (e n)) ∧
      (negligible fun n => win (d n) (i n) (p n)) ∧
      ∀ n pk, IsQueryBoundP (PrefixView.Series.attack d i p e n pk)
        (fun z => z.isRight = true) (s n) := by
  exact ⟨reliable d poly η rare hcomplete,
    UniformBits.Series.knowledge d h a poly project proofs binds small,
    (Hiding.Series.slot_iff d poly width δ sim priv).mpr hide,
    composition d i p (fromCodes d h) w a ok permitted poly
      close proofs binds (fees d h small) state issuer s cap⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.ByRole.Series
