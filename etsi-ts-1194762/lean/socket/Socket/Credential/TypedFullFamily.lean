-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedStateFamily
import Socket.Credential.TypedStateExchange

/-! # One family of local bit games for disclosure and issuance

Uniformity, class closure, binding and the signature reduction are
separate. A negligible reconstruction error for the presentation
projection also covers the generation of other public coordinates
during issuance. That leaves one approximation of the returned
wallet state and no extra factor for the number of issuance calls. -/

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

def fromCodes : ∀ n, Draws (d n) :=
  fun n => ⟨fun j => (h n j).length,fun j => (h n j).encode⟩

theorem fees (small : negligible (Sequence.mean x (UniformBits.Series.fees d h))) :
    negligible (Sequence.mean x (sampling d (fromCodes d h))) := by
  refine negligible_of_eventuallyLE (Eventually.of_forall (fun n => ?_)) small
  unfold Sequence.mean
  refine ENNReal.div_le_div_right (Finset.sum_le_sum (fun j _ => ?_)) _
  exact Individual.BitTape.sample_le (h n j) (Raw.rest (x n) j)

variable (a : Policy d)
    (ok : PrefixView.Series.Readers d i p → Prop) (permitted : Attacks d → Prop)

theorem presentationAndIssuance
    (poly : Cslib.PolynomiallyBounded fun n => (d n).P+1)
    (project : UniformBits.Series.Closure d h a)
    (close : Closure d i p (fromCodes d h) w a ok permitted)
    (proofs : UniformBits.Series.RandomRole d a)
    (binds : UniformBits.Series.Secure d a)
    (small : negligible (Sequence.mean x (UniformBits.Series.fees d h)))
    (state : negligible (adjustment d i p w))
    (issuer : PrefixView.Series.Secure d i permitted)
    (hide : ∀ n, (d n).c.PublicHiding)
    (complete : ∀ n j, ((x n).methods j).proof.Complete)
    (δ : Sequence.Rates x) (sim : negligible (Sequence.mean x δ))
    (priv : ∀ n j, ((x n).methods j).proof.Private (δ n j))
    (s : ℕ → ℕ)
    (cap : ∀ n pk u, IsQueryBoundP ((p n).before pk u)
      (fun z => z.isRight = true) (s n)) :
    Family.Perfect d ∧ UniformBits.Series.Knowledge d a ∧ Family.Statistical d ∧
    ∃ e : PrefixView.Series.Readers d i p, ok e ∧
      (∀ n, Prod.fst <$> PrefixView.audit (d n) (i n) (p n) (e n) =ᵈ
        play (d n) (i n) (p n)) ∧
      (negligible fun n => PrefixView.failure (d n) (i n) (p n) (e n)) ∧
      (negligible fun n => win (d n) (i n) (p n)) ∧
      ∀ n pk, IsQueryBoundP (PrefixView.Series.attack d i p e n pk)
        (fun z => z.isRight = true) (s n) := by
  have H := UniformBits.Series.composition d h a poly project proofs binds small
    hide complete δ sim priv
  exact ⟨H.1,H.2.1,H.2.2,composition d i p (fromCodes d h) w a ok permitted poly
    close proofs binds (fees d h small) state issuer s cap⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.ByRole.Series
