-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.MixedLayout
import Socket.FirstAccepting.Theorem
import Socket.Proofs.Joint

/-! # Conditional joint extraction for the four-address layout

The original-run winning predicate selects the issuer key and any additional
event W. On a returned presentation all four compatible pairs refer to that
same output. The joint conclusion keeps the socket's binding and core
failure alternatives. Local extractor soundness and commitment wiring are
explicit inputs to this theorem. -/

open OracleComp OracleSpec ENNReal
namespace DeviceBinding
open Star Socket

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L : ℕ}
    {Stmt Proof Commit : Fin 4 → Type} {Chal Out : Type}
    [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
    {S : StarSetting 4 Stmt Proof Commit PresentationHashAddress Chal Out} {I : Issuer F G L}

/-- A successful extraction gives the original-output pairs and the joint socket meaning.
The cost bound counts all runs of exactly the same extractor. -/
theorem mixedFirstAcceptingJoint
    (X : PairSocket F G L 3 S I) (payload : Fin 4 → Out → ByteArray)
    (hquery : ∀ i o, S.hashOf i o = mixedAddress i (payload i o))
    (ℓ : ℕ) (hbound : ∀ i, (X.slot i).Bound ∧ (X.slot i).ell ≤ ℓ)
    (hcore : X.CoreSound) (hplug : X.PlugSound) (hwired : X.Wired)
    (k : I.K) (W : Out → Prop) (q : ℕ)
    (P : OracleComp (ProverSpec PresentationHashAddress Chal) Out)
    (hq : IsQueryBoundP P (· matches .inr _) q) :
    letI : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) :=
      UniformAnswerMeasure.ofFiniteNonempty _
    let win := fun o => W o ∧ X.pkOf (S.stmt 0 o) = I.pk k
    let experiment := FirstAccepting.extract S X.slot q P
    (Pr{let b ← starVerifyRun (restrictS S win) P}[b = true] -
      ((q + 4) * ℓ : ℝ≥0∞) / Fintype.card Chal ≤
      Pr{let z ← experiment}[∃ o π₂, z.1 = some (o, π₂) ∧ S.ok o = true ∧ win o ∧
        CompatPairs S X.slot o π₂ ∧ X.JointConclusion k o π₂]) ∧
      expRuns experiment ≤ 1 + (q + 4 : ℝ≥0∞) := by
  let win := fun o => W o ∧ X.pkOf (S.stmt 0 o) = I.pk k
  obtain ⟨hs, hc⟩ := FirstAccepting.firstAcceptingPair S X.slot 1 ℓ
    (mixedHashMultOne S payload hquery) hbound q P
    ((isQueryBoundP_congr_pred fun t => by cases t <;> simp).mp hq) win
  simp only [Nat.cast_one, one_mul] at hs hc
  refine ⟨hs.trans (prEvent_mono _ _ _ ?_), hc⟩
  rintro z ⟨o, π₂, hz, ho, hw, hp⟩
  exact ⟨o, π₂, hz, ho, hw, hp, jointMeaning X hcore hplug hwired k o π₂ ho hw.2 hp⟩

end DeviceBinding
