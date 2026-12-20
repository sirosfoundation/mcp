-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixFamily
import Socket.Credential.TypedRelayCore
import Socket.Credential.OtherParameters
import Socket.Credential.IndependentChallenge

/-! # A predicate-only game, independent of the credential format -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Family

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Relay
variable (d : Description)
abbrev Statements := Stmt d × (Fin d.N → d.G)
abbrev Extract (T : Type) := Individual.Extractor Unit (Common d) T (Witness d)

/-- Include the common parameter in the chosen public input to the relation.
Use the actual sampled parameter at verification. -/
def openedGame : Individual.Task Unit (Common d) (d.U × Statements d)
    (Parameters d.Y) (Witness d) where
  setup _ := common d
  check _ h x y := x.1 = h.1 ∧ checks d h.1 h.2 (x.2.1,x.2.2,y)
  relation _ x r := ∀ j, predicate d.c d.phi j x.1 (predicateInput x.2.1 j x.2.2) (r j)

abbrev Clients (T : Type) := Individual.Prover Unit (Common d) (d.U × Statements d) (Parameters d.Y) T
abbrev Admissible := Individual.Admissible Unit (Common d) (d.U × Statements d) (Parameters d.Y) (Witness d)

theorem sameGame (k : Core d) : openedGame (install d k) = openedGame d := rfl
theorem sameKnowledge (k : Core d) (a : Admissible d) (ε : ℝ≥0∞) :
    (openedGame (install d k)).Knowledge (pure ()) a ε ↔
      (openedGame d).Knowledge (pure ()) a ε := Iff.rfl

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Family
