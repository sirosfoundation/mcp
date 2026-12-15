-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.G1SamplePrior

/-! # Sample an issuer and keep the public setup in the adaptive view

The honest setup jointly samples the exponent, the private credential
and the visible prefix. A public projection suffices for the simulation.
Both observers see the issuer point and that prefix. No fresh-key
simulation without an auxiliary pair is asserted. -/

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

noncomputable def real (setup : ProbComp (BLSScalar × PrivateCredential L × H)) := do
  let (_,w,h) ← setup
  Prod.mk ((pd h).W,h) <$> run ((f h).real w) steps (state h) (table h)

noncomputable def simulated (points : H → Points) (prefixLaw : ProbComp H) := do
  let h ← prefixLaw
  Prod.mk ((pd h).W,h) <$> run ((f h).priorSim (pd h) (points h)) steps (state h) (table h)

def visible (z : (BLSScalar × PrivateCredential L × H)) : H := z.2.2
variable (points : H → Points) (setup : ProbComp (BLSScalar × PrivateCredential L × H))

theorem adaptivePrivacy
    (key : ∀ z ∈ support setup, (pd z.2.2).W = z.1 • (pd z.2.2).bp2)
    (nd : ∀ z ∈ support setup, ∀ D, (pd z.2.2).pair D (pd z.2.2).bp2 = 0 → D = 0)
    (hHT : tomHT ≠ 0) (entries : 0 < limbs * cfg.reps)
    (s d : Nat)
    (active : ∀ z ∈ support setup, let h := z.2.2;
      readSample (pd h) (points h) ≠ none →
      OnPath ((f h).priorSim (pd h) (points h)) ((f h).Eligible z.2.1 z.1 (pd h).bp2)
        steps (state h) (table h) ∧
      ∃ prior : PriorAddresses, prior.Covers (table h) ∧ scalarCount prior ≤ s ∧ prior.device.length ≤ d) :
    viewDistance (real pd f steps state table setup)
      (simulated pd f steps state table points (visible <$> setup)) ≤
      Pr{let z ← setup}[readSample (pd z.2.2) (points z.2.2) = none] +
        cumulativeLoss steps s d := by
  let : MeasurableSpace (BLSScalar × PrivateCredential L × H) := ⊤
  let : MeasurableSpace ((BlsG2 × H) × Result S R Visible (Reply limbs cfg)) := ⊤
  let bad : Set (BLSScalar × PrivateCredential L × H) := {z | readSample (pd z.2.2) (points z.2.2) = none}
  simp only [real,simulated,visible,bind_map_left]
  have split := measureETVDist_bind_bind_le_of_bad setup
    (fun z => Prod.mk ((pd z.2.2).W,z.2.2) <$>
      run ((f z.2.2).real z.2.1) steps (state z.2.2) (table z.2.2))
    (fun z => Prod.mk ((pd z.2.2).W,z.2.2) <$>
      run ((f z.2.2).priorSim (pd z.2.2) (points z.2.2)) steps (state z.2.2) (table z.2.2))
    Measurable.of_discrete Measurable.of_discrete (bad := bad) MeasurableSet.of_discrete
    (cumulativeLoss steps s d) (by
      apply ae_evalDist_of_forall_mem_support setup
      rintro ⟨x,w,h⟩ hz good
      have use : readSample (pd h) (points h) ≠ none := good
      obtain ⟨path,prior,cover,hs,hd⟩ := active (x,w,h) hz use
      obtain ⟨t,hit⟩ := Option.ne_none_iff_exists'.mp use
      have short : (f h).priorSim (pd h) (points h) = (f h).sampleSim t := by
        simp only [Family.priorSim,hit]
      dsimp only at path ⊢
      rw [short] at path ⊢
      have valid := readSample_valid (pd h) x (key (x,w,h) hz) (nd (x,w,h) hz) hit
      exact (project_tv (Prod.mk ((pd h).W,h)) _ _).trans
        (((f h).adaptivePrivacyFromSample w x (pd h).bp2 t valid hHT entries steps
          (state h) (table h) path prior cover).trans (cumulativeLoss_mono _ hs hd)))
  rw [prEvent_eq_evalDist_of_discrete]
  refine split.trans (add_le_add le_rfl ?_)
  exact mul_le_of_le_one_right' (prob_le_one)


end Setup
end DeviceBinding.AcceptedTranscript.G1.Adaptive
