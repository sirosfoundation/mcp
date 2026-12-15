-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.BitProjection

/-! # Composition under uniform-bit local knowledge

Only public auxiliary inputs need be reconstructed. Under transparent
setup generation all these costs vanish. The class hypotheses still
require eligibility of the indicated algorithms. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Raw

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Individual.BitTape
attribute [local instance] Point.msgEq
variable (x : Point)

variable (k : Codes x) (roles : Roles x) (gate : Gate x)
    (allowed : x.Reporter → Prop)

def eligible {n : ℕ} (p : Prover x n) (r : Responses x k n) : Prop :=
  ∀ j, (roles j).reader _ (localProgram x k p j) (r j)

structure Closed : Prop where
  project : ∀ n p, gate.client n p → ∀ i, (roles i).client _ (localProgram x k p i)
  extract : ∀ n p, gate.client n p → ∀ r,
    eligible x k roles p r → gate.reader n p (recover x k p r)
  bind : ∀ n p, gate.client n p → ∀ r,
    eligible x k roles p r → allowed (report x k p r)

open Individual.BitTape
variable (ε : x.Index → ℝ≥0∞) (β : ℝ≥0∞)

def localGames : Prop :=
  ∀ i, Knowledge (x.component i) (roles i) (ε i)

theorem knowledge
    (close : Closed x k roles gate allowed)
    (localProofs : localGames x roles ε)
    (secure : Composite.Secure x.commit allowed β) :
    Knowledge (Composite.task x.whole x.commit) gate
      ((∑ i, ε i) + (∑ i, cost x k i) + β) := by
  intro n p hp
  choose r hr using (fun i => localProofs i _ _ (close.project n p hp i))
  have ok : eligible x k roles p r := fun j => (hr j).1
  refine ⟨_,close.extract n p hp r ok,?_⟩
  exact (bound x k p r).trans (add_le_add
    (add_le_add (Finset.sum_le_sum (fun j _ => (hr j).2)) le_rfl)
    (secure _ (close.bind n p hp r ok)))

theorem exactKnowledge
    (close : Closed x k roles gate allowed)
    (localProofs : localGames x roles ε)
    (secure : Composite.Secure x.commit allowed β)
    (exactCost : ∀ i, cost x k i = 0) :
    Knowledge (Composite.task x.whole x.commit) gate ((∑ i, ε i) + β) := by
  have H := knowledge x k roles gate allowed ε β close localProofs secure
  simpa only [exactCost,Finset.sum_const_zero,add_zero] using H

/-- Sufficient when the common commitment parameters and the other
published proof parameters retain the setup seeds. -/
theorem publicSeeds
    (ℓ : x.Index → ℕ) (g : ∀ i, Bits (ℓ i) → Visible x i)
    (back : ∀ i, Visible x i → Bits (ℓ i))
    (inverse : ∀ i, Function.LeftInverse (back i) (g i))
    (coins : ∀ i, rest x i =ᵈ g i <$> ($ᵗ Bits (ℓ i))) :
    ∀ j, cost x (fun i => Individual.BitTape.transparent (ℓ i) (g i) (back i)) j = 0 :=
  fun i => transparent_exact _ _ _ (inverse i) _ (coins i)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Raw
