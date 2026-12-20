-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1AdaptiveComposition
import DeviceBinding.G1PriorGrowth

/-! # Adaptive calls to the registered four-entry wallet -/

namespace DeviceBinding.AcceptedTranscript.G1.Adaptive

open G2 Socket OracleComp OracleSpec ENNReal MeasureTheory

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000

abbrev Visible := Option (Octets × ByteArray)
abbrev Reply (limbs : Nat) (cfg : TransferConfig) := DeviceAnswer .sharedBit limbs cfg.reps cfg.bc

/-- Request labels select the public inputs of the wallet and simulator.
The credential width is fixed for the same private witness. The limb count
and transfer configuration fix the common mixed table's answer type.
Signed positions, disclosures, nonce and scoped pseudonym may vary by request. -/
structure Family (R : Type) (limbs L : Nat) (cfg : TransferConfig) where
  count : R → Nat
  hidden : R → Nat
  coefficients : R → Nat
  source : (r : R) → BbsEphRequest limbs (count r) L
  date : (r : R) → DateRangePortConfig (count r)
  pm : (r : R) → PolynomialPseudonymPortConfig (count r) (coefficients r)
  context : (r : R) → RegisteredFrameContext (holderVerifierBase cfg (source r)) (date r) (pm r)
  pub : (r : R) → PublicParameters (context r) (hidden r)

namespace Family

variable {S R : Type} {limbs L : Nat} {cfg : TransferConfig} (f : Family R limbs L cfg)

/-- A fresh wide preparation and real presentation on the incoming mixed table. -/
noncomputable def real (w : PrivateCredential L) : Kernel R Visible (Reply limbs cfg) :=
  fun r table => (f.pub r).walletAfter table w

/-- A fresh public preparation and public simulation retaining all prior replies. -/
noncomputable def sim (x : BLSScalar) : Kernel R Visible (Reply limbs cfg) :=
  fun r table => (f.pub r).simulatorAfter table x

/-- The part of the one-shot bound independent of earlier address counts. -/
noncomputable def fixed (r : R) : ℝ≥0∞ :=
  preparationSamplerLoss (f.count r) + (f.pub r).stageLoss +
    (f.pub r).deviceCap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞))

/-- Per-request checks refer to actual registered parameters and a fixed
issuer. The numerical bounds constrain the configured sampler and device
sizes. -/
structure Eligible (w : PrivateCredential L) (x : BLSScalar) (bp : BlsG2)
    (step : Step S R Visible (Reply limbs cfg)) (r : R) : Prop where
  issuerBase : (f.pub r).bp₂ = bp
  issuerKey : (f.source r).issuer = x • bp
  disclosed : (f.pub r).disclosedMatches w
  nym : (f.pub r).nymMatches w
  admitted : (f.pub r).admitted w x
  sets : (f.pub r).transferSets ≤ step.maxSets
  cost : f.fixed r ≤ step.fixedLoss

theorem real_consistent (w : PrivateCredential L)
    (steps : List (Step S R Visible (Reply limbs cfg))) (state : S) (table : MixedTable limbs cfg)
    {out} (ho : out ∈ support (run (f.real w) steps state table)) :
    Consistent table out.1 out.2.2 :=
  run_consistent (f.real w) (fun r t _ h => (f.pub r).walletAfter_extends t w h) steps state table ho

theorem sim_consistent (x : BLSScalar)
    (steps : List (Step S R Visible (Reply limbs cfg))) (state : S) (table : MixedTable limbs cfg)
    {out} (ho : out ∈ support (run (f.sim x) steps state table)) :
    Consistent table out.1 out.2.2 :=
  run_consistent (f.sim x) (fun r t _ h => (f.pub r).simulatorAfter_extends t x h) steps state table ho

private theorem single (w : PrivateCredential L) (x : BLSScalar) (bp : BlsG2) (hHT : tomHT ≠ 0)
    (entries : 0 < limbs * cfg.reps) (step : Step S R Visible (Reply limbs cfg)) (r : R)
    (ok : f.Eligible w x bp step r) (table : MixedTable limbs cfg)
    (prior : PriorAddresses) (cover : prior.Covers table) :
    viewDistance (f.real w r table) (f.sim x r table) ≤
      callLoss step.fixedLoss (scalarCount prior) prior.device.length := by
  have one := (f.pub r).registeredFourEntryPrivacyAfter w x ok.disclosed ok.nym ok.admitted hHT entries
    table prior cover
  have cost : preparationSamplerLoss (f.count r) + (f.pub r).priorStageLoss prior =
      callLoss (f.fixed r) (scalarCount prior) prior.device.length := by
    unfold PublicParameters.priorStageLoss callLoss fixed scalarCount
    ac_rfl
  exact one.trans (cost.le.trans (callLoss_mono ok.cost le_rfl le_rfl))

private theorem sim_growth (w : PrivateCredential L) (x : BLSScalar) (bp : BlsG2)
    (step : Step S R Visible (Reply limbs cfg)) (r : R) (ok : f.Eligible w x bp step r)
    (table : MixedTable limbs cfg) (prior : PriorAddresses) (cover : prior.Covers table)
    (z : Visible × MixedTable limbs cfg) (hz : z ∈ support (f.sim x r table)) :
    ∃ next : PriorAddresses, next.Covers z.2 ∧ scalarCount next ≤ scalarCount prior + 3 ∧
      next.device.length ≤ prior.device.length + step.maxSets := by
  obtain ⟨next, saved, scalars, devices⟩ :=
    (f.pub r).simulatorAfter_growth table x prior cover hz
  exact ⟨next, saved, scalars, devices.trans (Nat.add_le_add_left ok.sets _)⟩

/-- The same credential is presented using fresh wallet draws on every call.
The simulated observer may react to all earlier outputs and aborts. Each
reachable request must match the common issuer, public disclosures and nym.
The budget grows automatically from the initial cover. -/
theorem adaptivePrivacy (w : PrivateCredential L) (x : BLSScalar) (bp : BlsG2)
    (hHT : tomHT ≠ 0) (entries : 0 < limbs * cfg.reps)
    (steps : List (Step S R Visible (Reply limbs cfg))) (state : S) (table : MixedTable limbs cfg)
    (valid : OnPath (f.sim x) (f.Eligible w x bp) steps state table)
    (prior : PriorAddresses) (cover : prior.Covers table) :
    viewDistance (run (f.real w) steps state table) (run (f.sim x) steps state table) ≤
      cumulativeLoss steps (scalarCount prior) prior.device.length :=
  run_tv (f.real w) (f.sim x) (f.Eligible w x bp) (f.single w x bp hHT entries)
    (f.sim_growth w x bp) steps state table valid prior cover _ _ le_rfl le_rfl

end Family
end DeviceBinding.AcceptedTranscript.G1.Adaptive
