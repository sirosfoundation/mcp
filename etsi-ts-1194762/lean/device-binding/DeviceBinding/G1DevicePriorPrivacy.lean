-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1DevicePrivacy

/-! # Shared-bit device simulation after prior queries to the mixed table -/

open OracleComp OracleSpec ENNReal MeasureTheory

set_option exponentiation.threshold 1024

namespace DeviceBinding.SharedBitWirePrivacy

open SharedBitLocalPrivacy SharedBitFSPrivacy

variable {G1 Tom : Type} {cfg : TransferConfig}
  [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]

private abbrev Reply (C : Context G1 Tom cfg) :=
  MixedChallenge .sharedBit C.stmt.commitments.length cfg.reps cfg.bc

/-- Only prior device addresses count toward the signing-point collision
bound. All scalar addresses and their replies are unrestricted. -/
theorem realMixed_simMixed_prior_tv (codec : PointEncoding G1 Tom) (C : Context G1 Tom cfg)
    (w : Witness C) (adm : Admitted C w) (hHT : C.HT ≠ 0)
    (hEntries : 0 < C.stmt.commitments.length * cfg.reps)
    (cache : Socket.Cache CanonicalFourSlot.Key (Reply C))
    (prior : List LogicalDeviceKey) (cover : ∀ a, (cache (.inr a)).isSome → a ∈ prior) :
    letI : MeasurableSpace (Output G1 Tom CanonicalFourSlot.Key cfg C.stmt.commitments.length (Reply C)) := ⊤
    measureETVDist (realMixed codec C w cache) (simMixed codec C cache) ≤
      rootLoss C prior.length + localSimulationLoss C.cap := by
  have bound := realProjected_simProjected_tv_of_prior (Answer := Reply C) C (mixedEncoder codec)
    (fun answer => answer.2.2) C.fallback w adm hHT hEntries cache (prior.map Sum.inr)
    (fun f h => List.mem_map.mpr ⟨(logicalEncoder codec).address f, cover _ h, rfl⟩)
  rw [List.length_map] at bound
  exact bound

end DeviceBinding.SharedBitWirePrivacy

namespace DeviceBinding.AcceptedTranscript.G2.FourEntryHolderConfig

open SharedBitFSPrivacy SharedBitWirePrivacy

variable {L N U k : Nat} {Tom : Type} {cfg : TransferConfig} [AddCommGroup Tom] [Module TomScalar Tom]
variable (h : FourEntryHolderConfig L N U k Tom cfg)

/-- Keep the full resulting table and the actual success or abort projection
of the four-entry wallet's device stage. The bound holds pointwise for any
incoming cache with the indicated device-key cover. -/
theorem deviceStage_simDeviceStage_prior_tv
    (adm : SharedBitLocalPrivacy.Admitted h.deviceContext h.deviceWitness)
    (hHT : h.deviceContext.HT ≠ 0) (hEntries : 0 < h.deviceContext.stmt.commitments.length * cfg.reps)
    (cache : h.Cache) (prior : List LogicalDeviceKey) (cover : ∀ a, (cache (.inr a)).isSome → a ∈ prior) :
    letI : MeasurableSpace (Option h.DeviceView × h.Cache) := ⊤
    measureETVDist (h.deviceStage.run cache) (h.simDeviceStage.run cache) ≤
      rootLoss h.deviceContext prior.length + localSimulationLoss h.deviceContext.cap := by
  classical
  let : MeasurableSpace (Option h.DeviceView × h.Cache) := ⊤
  let : MeasurableSpace (SharedBitFSPrivacy.Output BlsG1 Tom CanonicalFourSlot.Key cfg h.deviceContext.stmt.commitments.length
      (MixedChallenge .sharedBit h.deviceContext.stmt.commitments.length cfg.reps cfg.bc)) := ⊤
  exact (measureETVDist_map_le (realMixed h.deviceCodec h.deviceContext h.deviceWitness cache)
    (simMixed h.deviceCodec h.deviceContext cache)
    (fun o => (if aborts o.view then none else some o.view, o.cache)) Measurable.of_discrete).trans
    (realMixed_simMixed_prior_tv h.deviceCodec h.deviceContext h.deviceWitness adm hHT hEntries cache prior cover)

end DeviceBinding.AcceptedTranscript.G2.FourEntryHolderConfig
