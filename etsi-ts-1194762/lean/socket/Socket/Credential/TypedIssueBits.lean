-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedRelativeComposition
import Socket.Credential.BitComposition
import Socket.Credential.ReaderAlternatives

/-! # Issuance from uniform-bit local knowledge

Each local game samples a literal uniform tape. The reader may
either use reconstructed bits or factor through the generated state.
The latter case allows the auxiliary state to have been generated
using a private signing algorithm. Only its marginal law is charged.
A separate fee covers the common prefix once for the entire game. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.Relative

open Independent OracleComp OracleSpec ENNReal MeasureTheory Star

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq Point.msgEq

variable (d : Description) (i : Issuer d) (p : Wallet d i)
    (v : Plan d i p)

abbrev Codes := ∀ j : d.point.Index,
    Individual.BitTape.Code ((enlarge d v.coins).point.Coins Unit j)

variable (k : Codes d i p v) (a : Raw.Roles d.point) (rules : PrefixView.RulesAt d)
    (permitted : Composite.BindingProgram d.U d.F d.R → Prop)

def BitClosed (ζ : d.point.Index → ℝ≥0∞) : Prop :=
  (∀ j, (a j).client _ (Individual.BitTape.run (split d i p v j) (k j))) ∧
  (∀ j, Individual.BitTape.Transfer (split d i p v j) (k j) (a j)
    ((rules j).reader _ (split d i p v j)) (ζ j)) ∧
  (∀ r, admissible d i p v rules r → permitted (report d i p v r))

variable (ε ζ : d.point.Index → ℝ≥0∞) (β : ℝ≥0∞) (s : ℕ)

theorem bitComposition
    (close : BitClosed d i p v k a rules permitted ζ)
    (know : Raw.localGames d.point a ε)
    (secure : Composite.Secure d.c permitted β)
    (cap : ∀ pk h, IsQueryBoundP (p.before pk h) (fun u => u.isRight = true) s) :
    ∃ r : Listeners d i p v,
      let e := joint d i p v r
      admissible d i p v rules r ∧
      (Prod.fst <$> PrefixView.audit d i p e =ᵈ play d i p) ∧
      win d i p ≤ PrefixView.failure d i p e ∧
      PrefixView.failure d i p e ≤
        (∑ j, ε j) + (∑ j, ζ j) + β + fee d i p v +
          advantage d i p (PrefixView.core d i p e) ∧
      ∀ pk, IsQueryBoundP (forger d i p (PrefixView.core d i p e) pk)
        (fun u => u.isRight = true) s := by
  choose r hr using (fun j => Individual.BitTape.transfer (d.point.component j)
    (split d i p v j) (k j) (a j) ((rules j).reader _ (split d i p v j))
    (ε j) (ζ j) (know j) (close.1 j) (close.2.1 j))
  have ok : admissible d i p v rules r := fun j => (hr j).1
  refine ⟨r,ok,PrefixView.marginal d i p _,PrefixView.noRecord d i p _,?_,calls d i p _ s cap⟩
  refine (PrefixView.loss d i p _).trans (add_le_add ((error d i p v r).trans ?_) le_rfl)
  rw [← Finset.sum_add_distrib]
  exact add_le_add (add_le_add (Finset.sum_le_sum (fun j _ => (hr j).2))
    (secure _ (close.2.2 r ok))) le_rfl

variable (b : Generators d i p)
local notation "π" => (coinsAt d i p b)

theorem issuerBits
    (c : Codes d i p π)
    (close : BitClosed d i p π c a rules permitted ζ)
    (know : Raw.localGames d.point a ε)
    (secure : Composite.Secure d.c permitted β)
    (cap : ∀ pk h, IsQueryBoundP (p.before pk h) (fun u => u.isRight = true) s) :
    ∃ e : PrefixView.Reader d i p,
      (Prod.fst <$> PrefixView.audit d i p e =ᵈ play d i p) ∧
      win d i p ≤ PrefixView.failure d i p e ∧
      PrefixView.failure d i p e ≤ (∑ j, ε j) + (∑ j, ζ j) + β +
        advantage d i p (PrefixView.core d i p e) ∧
      ∀ pk, IsQueryBoundP (forger d i p (PrefixView.core d i p e) pk)
        (fun u => u.isRight = true) s := by
  obtain ⟨r,_,same,sub,bound,cost⟩ :=
    bitComposition d i p π c a rules permitted ε ζ β s close know secure cap
  rw [generator_fee,add_zero] at bound
  exact ⟨_,same,sub,bound,cost⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.Relative
