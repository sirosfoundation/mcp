-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryEnrolledSchedule

/-! # Selecting the original openings from a logged BBS vector

The witnesses are the ordered projection of the openings returned by the BBS
extraction. The issuance and original-reader premises are explicit. The result
does not construct the second BBS transcript.
-/

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open Socket CanonicalFourSlot
variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

/-- Use the selected opening list explicitly so it can be returned by a replay. -/
theorem enrolledOpenings_of_issuanceAgrees
    (a : InnerDigestNative.Observation Out limbs cfg.reps) (k : I.K)
    (Q : P256Point) (enrollment : DeviceEnrollment cfg.bx Q)
    (ops : DeviceOpenings) (m : Fin L → BLSScalar) (A : G1) (e : BLSScalar)
    (record : PresentationIssuance L) (hm : record.messages = m)
    (agree : IssuanceAgrees (codec := v.codec) v.scalar pg v.core enrollment a.output record)
    (sig : coreHolds v.core.sg pg (I.sk k) v.core.domain v.core.commitments
      v.core.committedIndexes v.core.disclosed ((v.scalar 0).statement a.output) (.sig ops m A e))
    (decoded : v.core.commitments ((v.scalar 0).statement a.output) =
      List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement a.output)).coreCommitments) :
    enrolledOpenings pg v a Q ((deviceWire v.codec).map fun i => ops.getD i (0, 0)) := by
  obtain ⟨range,wire⟩ := deviceWire_spec v.codec (v.device.statement a.output) _ cfg.bx decoded
  refine ⟨enrollment,?_,?_⟩
  · rw [wire]
    exact Socket.forall₂_wire sig.1 range
  · have values := (wiredDeviceLimbValues_eq_issued (deviceWire v.codec) ops _ m sig.2.1).trans (hm ▸ agree.2)
    simpa only [wiredDeviceLimbValues,List.map_map,Function.comp_def] using values

/-- Instantiate attribution with membership in the single-enrollment issuer log. -/
theorem enrolledOpenings_of_loggedVector
    (a : InnerDigestNative.Observation Out limbs cfg.reps) (k : I.K)
    (Q : P256Point) (enrollment : DeviceEnrollment cfg.bx Q)
    (ops : DeviceOpenings) (m : Fin L → BLSScalar) (A : G1) (e : BLSScalar)
    (log : List (Fin L → BLSScalar)) (mem : m ∈ log) (signedIndex : Fin limbs → Fin L)
    (policy : ∀ v ∈ log, matchesIssuedDeviceValues signedIndex enrollment.issuedLimbs v = true)
    (hlen : (v.core.committedIndexes ((v.scalar 0).statement a.output)).length = coreCount)
    (pos : ∀ j, (v.core.committedIndexes ((v.scalar 0).statement a.output))[(v.codec.request.corePosition j).val]'(by simpa only [hlen] using (v.codec.request.corePosition j).isLt)
        = signedIndex j)
    (sig : coreHolds v.core.sg pg (I.sk k) v.core.domain v.core.commitments
      v.core.committedIndexes v.core.disclosed ((v.scalar 0).statement a.output) (.sig ops m A e))
    (decoded : v.core.commitments ((v.scalar 0).statement a.output) =
      List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement a.output)).coreCommitments)
    (dom : v.core.domain ((v.scalar 0).statement a.output) = I.dom (I.pk k)) :
    enrolledOpenings pg v a Q ((deviceWire v.codec).map fun i => ops.getD i (0, 0)) := by
  let record : PresentationIssuance L := ⟨Q, I.dom (I.pk k), m⟩
  have membership : record ∈ enrolledIssuerLog I k Q log := List.mem_map.mpr ⟨m, mem, rfl⟩
  have agree := enrolledIssuerLog_scope k pg v.scalar v.core enrollment log signedIndex
    policy a.output hlen pos record membership dom.symm
  exact enrolledOpenings_of_issuanceAgrees pg v a k Q enrollment ops m A e record rfl agree sig decoded

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
