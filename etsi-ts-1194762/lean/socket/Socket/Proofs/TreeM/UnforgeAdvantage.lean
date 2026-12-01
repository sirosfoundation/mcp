-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.TreeM.Extraction
import Socket.Proofs.TreeM.UnforgeBound

/-!
# Unforgeability advantage for the multi-round tree extractor
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L P M : ℕ}
  {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
  {S : StarSetting M Stmt Proof Commit H Chal Out} {I : Issuer F G L}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Msg Nonce : Type} [SampleableType Nonce]

/-- The reduction advantage bound with the named multi-round extractor. -/
theorem unforgeTreeAdvantageK' [Fintype Nonce] [DecidableEq Msg] [Inhabited Msg] [DecidableEq F]
    (X : LayoutSocket F G L P S I) (enc : Msg → F) (issOK : (Fin L → Msg) → Prop)
    (binds : (i : Fin M) → Stmt i → Nonce → Prop) (ν : Fin M → ℕ)
    (disclosed : Out → List (Fin L × Msg)) {ℓ : ℕ}
    (hcons : ∀ t, (X.layout.proof t).Consistent S) (hbnd : ∀ t, (X.layout.proof t).Bounded ℓ)
    (hcore : X.CoreSound) (hplug : X.PlugSound) (hwired : X.Wired)
    (hdisc : DisclosedOKT X enc disclosed) (hdom : DomOKT X) (hiss : IssLinkT X enc issOK)
    (hν : NonceBoundT binds ν) (q₂ : ℕ)
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    let E : LayoutExtractor X q₂ := treeExtractor S X.layout q₂
    adv (unforgeExpT X enc issOK binds disclosed A) ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
      (q₂ + M) * ∑ t, (X.layout.proof t).kappa (Fintype.card Chal) +
      adv (forgeExp I X.sg (rForgeT X enc issOK A E)) +
      adv (keyExp I (rKeyT X enc issOK A E)) +
      adv (relExp (allGens X.sg X.pg) (rRelT X enc issOK A E)) +
      adv (collExp enc (rCollT X enc issOK disclosed A E)) +
      ∑ p, adv (brkExpT X p (rBrkT X enc issOK A E p)) := by
  dsimp only
  exact unforgeTreeAdvantageOfRestrictedExtraction X (treeExtractor S X.layout q₂) _
    (fun W Pv hPv => treeExtractionMW S X.layout hcons hbnd W Pv q₂ hPv)
    enc issOK binds ν disclosed hcore hplug hwired hdisc hdom hiss hν A q₁ hq₁ hq₂

end Socket
