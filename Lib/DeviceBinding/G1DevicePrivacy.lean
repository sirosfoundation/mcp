-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2FourHolder

/-! # Privacy of the registered device stage on the shared mixed oracle -/

open OracleComp OracleSpec ENNReal MeasureTheory

set_option exponentiation.threshold 1024
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

namespace DeviceBinding.SharedBitWirePrivacy

open SharedBitLocalPrivacy SharedBitFSPrivacy

variable {G1 Tom : Type} {cfg : TransferConfig}
  [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]

private abbrev MixedAnswer (C : Context G1 Tom cfg) :=
  MixedChallenge .sharedBit C.stmt.commitments.length cfg.reps cfg.bc

/-- The device simulator draws all coordinates of each shared-oracle answer.
It simulates the salted signature point and the complete local retry view, and
programs the whole answers at the entered canonical device addresses. -/
noncomputable def simMixed (codec : PointEncoding G1 Tom) (C : Context G1 Tom cfg)
    (cache : Socket.Cache CanonicalFourSlot.Key (MixedAnswer C)) :
    ProbComp (Output G1 Tom CanonicalFourSlot.Key cfg C.stmt.commitments.length (MixedAnswer C)) :=
  simProjected (Answer := MixedAnswer C) C (mixedEncoder codec) (fun answer => answer.2.2) C.fallback cache

/-- With only scalar entries at ingress, device programming incurs just the
within-device candidate collision bound and the local simulation loss. -/
theorem realMixed_simMixed_tv (codec : PointEncoding G1 Tom) (C : Context G1 Tom cfg)
    (w : Witness C) (adm : Admitted C w) (hHT : C.HT ≠ 0)
    (hEntries : 0 < C.stmt.commitments.length * cfg.reps)
    (cache : Socket.Cache CanonicalFourSlot.Key (MixedAnswer C))
    (hFresh : ∀ key : LogicalDeviceKey, cache (.inr key) = none) :
    letI : MeasurableSpace (Output G1 Tom CanonicalFourSlot.Key cfg C.stmt.commitments.length (MixedAnswer C)) := ⊤
    measureETVDist (realMixed codec C w cache) (simMixed codec C cache) ≤
      candidateCollisionLoss C.sets + localSimulationLoss C.cap :=
  realProjected_simProjected_tv_of_fresh (Answer := MixedAnswer C) C (mixedEncoder codec)
    (fun answer => answer.2.2) C.fallback w adm hHT hEntries cache (fun frame => hFresh ((logicalEncoder codec).address frame))

/-- The device stage's public return on the mixed cache. The view on success
has the salt, nonce point and all fields consumed by the device wire framer. -/
noncomputable def simMixedStage (codec : PointEncoding G1 Tom) (C : Context G1 Tom cfg)
    (cache : Socket.Cache CanonicalFourSlot.Key (MixedAnswer C)) :
    ProbComp (Option (SharedBitLocalPrivacy.View G1 Tom C.stmt.commitments.length) ×
      Socket.Cache CanonicalFourSlot.Key (MixedAnswer C)) := by
  classical
  exact (fun o => (if aborts o.view then none else some o.view, o.cache)) <$> simMixed codec C cache

end DeviceBinding.SharedBitWirePrivacy

namespace DeviceBinding.AcceptedTranscript.G2.FourEntryHolderConfig

open SharedBitFSPrivacy SharedBitWirePrivacy

variable {L N U k : Nat} {Tom : Type} {cfg : TransferConfig} [AddCommGroup Tom] [Module TomScalar Tom]
variable (h : FourEntryHolderConfig L N U k Tom cfg)

/-- Apply the wallet's device success projection to a simulated device view.
The typed view retains salt, randomized `K`, and proof fields for the existing
wire framer. Both kinds of exhaustion return `none` with the final shared cache. -/
noncomputable def simDeviceStage : ScalarRun h.DeviceReply (Option h.DeviceView) :=
  simMixedStage h.deviceCodec h.deviceContext

/-- The device loss available to a four-entry hybrid after a scalar-only prefix. -/
noncomputable def deviceSimulationLoss : ℝ≥0∞ :=
  candidateCollisionLoss h.deviceContext.sets + localSimulationLoss h.deviceContext.cap

/-- Keep the returned proof or abort and the same cache interface in the last
holder hybrid. The full device trace satisfies the underlying mixed bound. -/
theorem deviceStage_simDeviceStage_tv
    (adm : SharedBitLocalPrivacy.Admitted h.deviceContext h.deviceWitness)
    (hHT : h.deviceContext.HT ≠ 0) (hEntries : 0 < h.deviceContext.stmt.commitments.length * cfg.reps)
    (cache : h.Cache) (hFresh : ∀ key : LogicalDeviceKey, cache (.inr key) = none) :
    letI : MeasurableSpace (Option h.DeviceView × h.Cache) := ⊤
    measureETVDist (h.deviceStage.run cache) (h.simDeviceStage.run cache) ≤ h.deviceSimulationLoss := by
  classical
  let : MeasurableSpace (Option h.DeviceView × h.Cache) := ⊤
  let : MeasurableSpace (SharedBitFSPrivacy.Output BlsG1 Tom CanonicalFourSlot.Key cfg h.deviceContext.stmt.commitments.length
      (MixedChallenge .sharedBit h.deviceContext.stmt.commitments.length cfg.reps cfg.bc)) := ⊤
  exact (measureETVDist_map_le (realMixed h.deviceCodec h.deviceContext h.deviceWitness cache)
    (simMixed h.deviceCodec h.deviceContext cache)
    (fun o => (if aborts o.view then none else some o.view, o.cache)) Measurable.of_discrete).trans
    (realMixed_simMixed_tv h.deviceCodec h.deviceContext h.deviceWitness adm hHT hEntries cache hFresh)

end DeviceBinding.AcceptedTranscript.G2.FourEntryHolderConfig
