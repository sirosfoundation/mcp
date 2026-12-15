-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.G1SampleSetup

/-! # Averaging an adaptive continuation with a previous public proof

The common setup supplies one already accepted typed BBS proof at the
sampled issuer key. The public simulator needs neither the sampled
exponent nor the private credential. The earlier acceptance is a
support condition on the setup, not an event we condition on later. -/

namespace DeviceBinding.AcceptedTranscript.G1.Adaptive

open G2 Socket OracleComp OracleSpec ENNReal MeasureTheory BbsVectorPrivacy
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000

namespace Setup

variable {H GT S R : Type} {limbs L : Nat} {cfg : TransferConfig}
  [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (pd : H → Agm.Bbs.PairingData BLSScalar BlsG1 BlsG2 GT)
  (f : H → Family R limbs L cfg)
  (steps : List (Step S R Visible (Reply limbs cfg)))
  (state : H → S) (table : H → MixedTable limbs cfg)

local notation "Points" => Option (BlsG1 × BlsG1)

variable (points : H → Points) (setup : ProbComp (BLSScalar × PrivateCredential L × H))

theorem adaptivePrivacyWithAccepted
    (key : ∀ z ∈ support setup, (pd z.2.2).W = z.1 • (pd z.2.2).bp2)
    (nd : ∀ z ∈ support setup, ∀ D, (pd z.2.2).pair D (pd z.2.2).bp2 = 0 → D = 0)
    (hHT : tomHT ≠ 0) (entries : 0 < limbs * cfg.reps)
    (s d : Nat)
    (priorAccepted : ∀ z ∈ support setup, let h := z.2.2;
      ∃ (l n : Nat) (r : BbsPortRequest l n) (stmt : BbsPortStatement l n)
        (proof : Agm.Bbs.Proof BLSScalar) (answer : Nat),
        (bbsPortFs r (pd h)).accepts stmt proof answer = true ∧
        points h = some (stmt.Abar,stmt.Bbar))
    (active : ∀ z ∈ support setup, let h := z.2.2;
      OnPath ((f h).priorSim (pd h) (points h)) ((f h).Eligible z.2.1 z.1 (pd h).bp2)
        steps (state h) (table h) ∧
      ∃ prior : PriorAddresses, prior.Covers (table h) ∧ scalarCount prior ≤ s ∧ prior.device.length ≤ d) :
    viewDistance (real pd f steps state table setup)
      (simulated pd f steps state table points (visible <$> setup)) ≤
      cumulativeLoss steps s d := by
  have hit : Pr{let z ← setup}[readSample (pd z.2.2) (points z.2.2) = none] = 0 := by
    apply (OracleComp.prEvent_eq_zero_iff _ _).mpr
    intro z hz
    obtain ⟨_,_,_,_,_,_,ok,same⟩ := priorAccepted z hz
    rw [same]
    exact readSample_of_accepts (pd z.2.2) ok
  have bound := adaptivePrivacy pd f steps state table points setup key nd hHT entries s d
    (fun z hz _ => active z hz)
  rwa [hit,zero_add] at bound

end Setup
end DeviceBinding.AcceptedTranscript.G1.Adaptive
