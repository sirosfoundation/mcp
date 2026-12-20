-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1DevicePrivacy

/-! # Shared-bit device simulation after prior queries to the mixed table -/

open OracleComp OracleSpec ENNReal MeasureTheory

set_option exponentiation.threshold 1024

namespace DeviceBinding.RootProgramming

variable {Key Answer Proof : Type} [DecidableEq Key] [SampleableType Answer]

/-- Every previously occupied cell survives lazy execution, including a
cell revisited by a failed candidate. All coordinates of its answer agree. -/
theorem lazy_preserves_prior (cs : List (Candidate Key Answer Proof))
    (cache : Socket.Cache Key Answer) {result : Result Key Answer Proof}
    (supported : result ∈ support (lazy cs cache))
    (key : Key) (reply : Answer) (prior : cache key = some reply) :
    result.cache key = some reply := by
  rw [← support_eq_of_evalDistEq (drive_true_eq_lazy cs cache), support_map] at supported
  rcases supported with ⟨answers, -, rfl⟩
  induction cs generalizing cache answers with
  | nil => simpa only [drive] using prior
  | cons c tail ih =>
    cases answers with
    | nil => simpa only [drive] using prior
    | cons fresh rest =>
      let a := (cache c.key).getD fresh
      let next := Function.update cache c.key (some a)
      have kept : next key = some reply := by
        by_cases same : key = c.key
        · subst key
          simp [next, a, prior]
        · exact (Function.update_of_ne same _ _).trans prior
      simp only [drive, ↓reduceIte]
      split
      · exact ih next kept rest
      · exact kept

end DeviceBinding.RootProgramming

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

/-- A supported real view on the mixed oracle always extends its input
table, even if the signer stops or all candidate sets fail. -/
theorem realMixed_preserves_prior (codec : PointEncoding G1 Tom) (C : Context G1 Tom cfg)
    (w : Witness C) (cache : Socket.Cache CanonicalFourSlot.Key (Reply C))
    {out : Output G1 Tom CanonicalFourSlot.Key cfg C.stmt.commitments.length (Reply C)}
    (supported : out ∈ support (realMixed codec C w cache)) :
    ∀ key reply, cache key = some reply → out.cache key = some reply := by
  simp only [realMixed, realProjected, mem_support_bind_iff, support_map, Set.mem_image] at supported
  obtain ⟨_, _, r, hr, rfl⟩ := supported
  exact RootProgramming.lazy_preserves_prior _ _ hr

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

/-- The device stage retains earlier answers on success and abort. -/
theorem deviceStage_preserves_prior (cache : h.Cache) {out : Option h.DeviceView × h.Cache}
    (supported : out ∈ support (h.deviceStage.run cache)) :
    ∀ key reply, cache key = some reply → out.2 key = some reply := by
  classical
  change out ∈ support ((fun o => (if aborts o.view then none else some o.view, o.cache)) <$>
    realMixed h.deviceCodec h.deviceContext h.deviceWitness cache) at supported
  rw [support_map] at supported
  obtain ⟨o, ho, rfl⟩ := supported
  exact realMixed_preserves_prior h.deviceCodec h.deviceContext h.deviceWitness cache ho

end DeviceBinding.AcceptedTranscript.G2.FourEntryHolderConfig
