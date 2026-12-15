-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.SelectionLift
import Socket.Credential.KnowledgeBits
import Socket.Credential.AsymptoticLoss

/-! # Negligible fixed-statement loss with a one-query distinction

For a context containing n free bits, sample an independent public
n-bit label. The change to statistical simulation is at most 2⁻ⁿ for
every fixed true statement in a protocol family. The same eligible
pair across contexts suffices for a distance-one adaptive experiment. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.SelectionTest

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Individual
open BitTape

theorem uniform_bits (n : ℕ) (x : Bits n) :
    Pr{let j ← ($ᵗ Bits n : ProbComp _)}[j = x] = 1 / (2 : ℝ≥0∞)^n := by
  rw [uniform]
  simp [Bits]

variable (d : ℕ → Description)
    (label : ∀ n, (d n).Context → Bits n)
    (bit : ∀ n, Issue.Values (d n) → Bool)

def altered (n : ℕ) : Description :=
  Exchange.install (d n) (alt (d n) ($ᵗ Bits n) (label n) (bit n))

theorem fixed (priv : Family.Statistical d) :
    Family.Statistical (altered d label bit) := by
  obtain ⟨δ,negl,ok⟩ := priv
  exact ⟨_,negligible_add inverseTwoPow_negligible negl,
    fun n => private_transfer (d n) ($ᵗ Bits n) (label n) (bit n)
      (δ n) _ (ok n) (fun i => (uniform_bits n i).le)⟩

theorem gap (priv : Family.Statistical d)
    (pair : ∀ n, Collusion.Query (d n))
    (ctx : ∀ n, Bits n → (d n).Context)
    (names : ∀ n, Function.RightInverse (ctx n) (label n))
    (diff : ∀ n b, bit n ((pair n).holder b).1 = b) :
    Family.Statistical (altered d label bit) ∧
    ∀ n, Session.tv
      (distribution (d n) ($ᵗ Bits n) (label n) (bit n) (pair n) (ctx n) false)
      (distribution (d n) ($ᵗ Bits n) (label n) (bit n) (pair n) (ctx n) true) = 1 :=
  ⟨fixed d label bit priv,fun n => separated (d n) _ (label n) (bit n)
    (pair n) (ctx n) (names n) (diff n)⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.SelectionTest
