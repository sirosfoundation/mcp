-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.BitComposition
import Socket.Credential.TypedFamily

/-! # Direct composition for provers on uniform bit strings

The credential and all additional proofs use uniform-bit knowledge
hypotheses. The composite prover and extractor see the same uniform
string. Statistical simulation still compares joint laws of parameters
and the entire presentation for each fixed true input. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.UniformBits

open Independent OracleComp OracleSpec ENNReal MeasureTheory Filter

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Individual.BitTape
attribute [local instance] Description.msgEq Point.msgEq

variable (d : Description)
local notation "x" => d.point

abbrev Witness := (Fin d.L → d.F) × d.A × Parameters d.Aux
abbrev Gate := Class (Raw.Params x) (Raw.Claim x) (Raw.Proof x) (Witness d)

def strip {n : ℕ} (e : Raw.Reader x n) : Output (Raw.Params x) (Witness d) n :=
  fun h tape => Option.map (raw d.c d.verify d.phi d.core d.plugins) <$> e h tape

def internalGate (g : Gate d) : Raw.Gate x where
  client := g.client
  reader _ p e := g.reader _ p (strip d e)

theorem loss {n : ℕ} (b : Raw.Prover x n) (r : Raw.Reader x n) :
    d.task.error (pure ()) (prover b) (extractor (strip d r)) ≤
      (Composite.task (x).whole d.c).error (pure ()) (prover b) (extractor r) :=
  miss d.c d.verify d.phi d.core d.plugins (prover b) (extractor r)

variable (g : Gate d)

theorem knowledge (ε : ℝ≥0∞)
    (low : Knowledge (Composite.task (x).whole d.c) (internalGate d g) ε) :
    Knowledge d.task g ε := by
  intro n p hp
  obtain ⟨r,hr,h⟩ := low n p hp
  exact ⟨strip d r,hr,(loss d p r).trans h⟩

theorem composition
    (k : Raw.Codes x) (roles : Raw.Roles x) (allowed : (x).Reporter → Prop)
    (ε δ : (x).Index → ℝ≥0∞) (β : ℝ≥0∞)
    (close : Raw.Closed x k roles (internalGate d g) allowed)
    (proofs : Raw.localGames x roles ε)
    (secure : Composite.Secure d.c allowed β)
    (hide : d.c.PublicHiding)
    (h : ∀ i, ((x).methods i).proof.Complete)
    (priv : ∀ i, ((x).methods i).proof.Private (δ i)) :
    d.protocol.Complete ∧
    Knowledge d.task g ((∑ i, ε i) + (∑ i, Raw.cost x k i) + β) ∧
    d.protocol.Private (∑ i, δ i) := by
  refine ⟨perfect d.c d.verify d.phi d.core d.plugins d.dummy ?_,
    knowledge d g _ (Raw.knowledge x k roles (internalGate d g) allowed ε β close proofs secure),
    private_view d.c d.verify d.phi d.core d.plugins d.dummy _ ?_⟩
  · exact Composite.complete (x).whole d.c
      (installed (x).request d.c (x).methods (x).ports) d.dummy h
  · exact Composite.privacy (x).whole d.c
      (installed (x).request d.c (x).methods (x).ports) d.dummy δ priv hide

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.UniformBits
