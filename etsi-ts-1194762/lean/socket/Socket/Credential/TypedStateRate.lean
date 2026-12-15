-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedStateBits

/-! # A uniformly selected local game for the issuance reduction

All local bit algorithms are fixed before the public role is
sampled. Factorization here is a relation between one family of
bit readers and one family of state procedures. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.ByRole

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq Point.msgEq
variable (d : Description) (i : Issuer d) (p : Wallet d i)

open Individual.BitTape (Bits prover extractor)

variable (g : Draws d) {l : ℕ} (w : Params d → Bits l → Visible d i p)
local notation "m" => d.point.whole
local notation "wp" => (Composite.program (writer d i p))
local notation "sim" => (Conditional.Given.distribution w)
local notation "cer" => (ceremony d.point.methods)

abbrev Response := ∀ j : d.point.Index,
  Individual.BitTape.Output (d.point.S j) (d.point.W j) (g.length j + l)

variable (r : Response d g (l := l)) (u : VisibleReaders d i p)

def Implements : Prop :=
  ∀ j, Conditional.Given.Factors (supply d i p g w j) (u j) (r j)

noncomputable def localRisk :=
  d.point.advantage (D := fun j => Bits (g.length j + l))
    (fun j => prover (algorithm d i p g w j)) (fun j => extractor (r j))

theorem rate (uses : Implements d i p g w r u) :
    let e := stateReader d i p u
    PrefixView.failure d i p e ≤
      ((d.P+1 : ℕ) : ℝ≥0∞) * localRisk d i p g w r +
        (∑ j, publicError d g j) + d.point.breaks (stateBinder d i p w u) +
        stateCost d i p sim + advantage d i p (PrefixView.core d i p e) := by
  dsimp only
  refine (PrefixView.loss d i p _).trans (add_le_add ?_ le_rfl)
  unfold localRisk
  erw [Point.average d.point (D := fun j => Bits (g.length j + l))
    (fun j => prover (algorithm d i p g w j)) (fun j => extractor (r j))]
  rw [← Finset.sum_add_distrib]
  refine charged d i p sim (stateReaders d i p u) _ ?_
  intro j
  let v := supply d i p g w j
  let q := (d.point.methods j).setup
  have H := Conditional.Given.transfer m d.c wp sim v
    (d.point.adapter j) (u j) q (r j) (uses j)
  refine H.trans (add_le_add le_rfl ?_)
  exact Conditional.Given.cost (k := cer) d.c j q (g.publicParams j) w
    (fun z => (d.point.adapter j).params z ▸ (d.point.methods j).proof.independent z)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.ByRole
