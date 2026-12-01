-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.TreeM.Full
import Socket.Proofs.TreeM.UnforgeAdvantage

/-!
# Unforgeability with multi-round tree plugins
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L P M : ℕ}
  {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
  {S : StarSetting M Stmt Proof Commit H Chal Out} {I : Issuer F G L}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Msg Nonce : Type} [SampleableType Nonce]

/-- Unforgeability and the expected run cost for the named multi-round extractor. -/
theorem unforgeTreeK' [Fintype Nonce] [DecidableEq Msg] [Inhabited Msg] [DecidableEq F]
    (X : LayoutSocket F G L P S I) (enc : Msg → F) (issOK : (Fin L → Msg) → Prop)
    (binds : (i : Fin M) → Stmt i → Nonce → Prop) (ν : Fin M → ℕ)
    (disclosed : Out → List (Fin L × Msg)) (ℓ : ℕ) :
    unforgeTreeStatementK' X enc issOK binds ν disclosed ℓ := by
  intro hcons hbnd hcore hplug hwired hdisc hdom hiss hν q₂
  exact ⟨fun Pv hPv => (treeExtractionK' S X.layout ℓ hcons hbnd q₂ Pv hPv).2,
    unforgeTreeAdvantageK' X enc issOK binds ν disclosed hcons hbnd hcore hplug hwired
      hdisc hdom hiss hν q₂⟩

end Socket
