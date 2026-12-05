-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaReplayRegistered

/-! # Exact-message recovery at the registered device socket -/

namespace DeviceBinding.SharedShaReplay

open Socket Star CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1) (GT HT : Tom)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

local notation "Observation" => InnerDigestNative.Observation Out limbs cfg.reps

/-- The native proof supplied to the device socket by the registered observer. -/
noncomputable def observedDeviceProof (valid : cfg.Valid) (obs : Observation) :
    NativeDeviceProof G1 Tom profile limbs cfg :=
  let d := Signing.rawDeviceTupleEquiv profile limbs cfg.reps cfg.bc (valid.challengeMax.trans (by decide))
  (⟨v.codec.nativeFirst (v.device.statement obs.output) (v.device.first obs.output),
    v.device.response obs.output⟩, (d (obs.binding, obs.words)).1)

/-- Project the actual original acceptance to local device acceptance and freshness
of exactly the message read by that socket. The observation and signing log are
the original ones. -/
theorem registeredScore_implies_deviceSocket (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray) (obs : Observation) (log : SigningLog)
    (accepted : registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce (obs, log) = true) :
    nativeDeviceChecks p256_order_annihilates (fun _ => InnerDigestSigning.p256Representative obs.inner) pg GT HT
      (v.codec.nativeStatement (v.device.statement obs.output) cfg.bx)
      (observedDeviceProof (profile := profile) pg v valid obs) ∧
    Signing.MessageFresh log (innerMessage pg v obs.output) := by
  classical
  simp only [registeredScore, innerScore, nativeAccepts, Bool.and_eq_true] at accepted
  have localCheck := (List.all_eq_true.mp accepted.2) (Fin.last 3) (by simp)
  have guard := @of_decide_eq_true _ (Classical.propDecidable _) accepted.1.2
  have fresh := guard.2.2.1
  simp only [nativeCheckAt, Fin.lastCases_last] at localCheck
  have checked := @of_decide_eq_true _ _ localCheck
  exact ⟨checked, fresh⟩

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- The successful, attributed BBS core result supplies the enrolled openings
at the original EV-3 positions. This uses the core result and its decoded
commitment vector directly. -/
theorem deviceSocket_openings_of_core {Q : P256Point} (enrollment : DeviceEnrollment cfg.bx Q)
    (out : Out) (k : I.K) (openings : DeviceOpenings) (m : Fin L → BLSScalar) (A : G1) (e : BLSScalar)
    (coreDecoded : v.core.commitments ((v.scalar 0).statement out) =
      List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement out)).coreCommitments)
    (coreResult : coreHolds v.core.sg pg (I.sk k) v.core.domain v.core.commitments
      v.core.committedIndexes v.core.disclosed ((v.scalar 0).statement out) (.sig openings m A e))
    (attributed : issuedDeviceValues (deviceWire v.codec) (v.core.committedIndexes ((v.scalar 0).statement out)) m =
      enrollment.issuedLimbs) :
    ∃ enrolled : DeviceOpenings, List.Forall₂ (Opens pg)
      (v.codec.nativeStatement (v.device.statement out) cfg.bx).val.commitments enrolled ∧
      enrolled.map (fun op => op.1.val) = enrollment.issuedLimbs := by
  obtain ⟨inRange, commitments⟩ := deviceWire_spec v.codec (v.device.statement out) _ cfg.bx coreDecoded
  refine ⟨(deviceWire v.codec).map (fun i => openings.getD i (0, 0)), ?_, ?_⟩
  · rw [commitments]
    exact forall₂_wire coreResult.1 inRange
  · rw [List.map_map]
    exact (wiredDeviceLimbValues_eq_issued _ _ _ _ coreResult.2.1).trans attributed

/-- The actual local result contains either a Tom collision or different openings
of the same designated BLS commitment. -/
def DeviceSocketBreak {G1 Tom : Type} [AddCommGroup G1] [Module BLSScalar G1]
    [AddCommGroup Tom] [Module TomScalar Tom] (pg : PedGens G1) (GT HT : Tom)
    (enrolled : DeviceOpenings) : DeviceSignatureResult → Prop
  | .inr collision => ValidTomCollision GT HT collision
  | .inl (openings, _) => ∃ a b, (a, b) ∈ openings.zip enrolled ∧ PedRel pg a b

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
/-- The same original byte message and announced nonce point as the public
byte-signing reduction, with a signature supplied only by the device socket. -/
noncomputable def deviceSocketOutcome (obs : Observation) (result : DeviceSignatureResult)
    (originalLog allLog : SigningLog) : Signing.LateOutcome P256Scalar P256Point ByteArray :=
  ⟨some (signingTarget v.device obs.output), result.getLeft?.map Prod.snd, originalLog, allLog⟩

/-- Two accepting observations of the device socket suffice for the exact-message
recovery event, or an explicit binding break. The trusted enrolled openings
must open the original socket's designated commitments. The replay keeps the
actual statement, first-message bytes and digest representative; other socket
proofs and their extractor results are immaterial to this implication. -/
theorem deviceSocket_lateOriginalWin_or_break [DecidableEq Tom] (valid : cfg.Valid)
    (Q : P256Point) (enrollment : DeviceEnrollment cfg.bx Q)
    (original child : Observation) (originalLog allLog : SigningLog) (enrolled : DeviceOpenings)
    (opensEnrolled : List.Forall₂ (Opens pg)
      (v.codec.nativeStatement (v.device.statement original.output) cfg.bx).val.commitments enrolled)
    (issued : enrolled.map (fun op => op.1.val) = enrollment.issuedLimbs)
    (fresh : Signing.MessageFresh originalLog (innerMessage pg v original.output))
    (sameKey : v.codec.hashIn (v.device.statement child.output) (v.device.first child.output) =
      v.codec.hashIn (v.device.statement original.output) (v.device.first original.output))
    (sameRep : InnerDigestSigning.p256Representative child.inner =
      InnerDigestSigning.p256Representative original.inner)
    (acceptOriginal : nativeDeviceChecks p256_order_annihilates
      (fun _ => InnerDigestSigning.p256Representative original.inner) pg GT HT
      (v.codec.nativeStatement (v.device.statement original.output) cfg.bx)
      (observedDeviceProof (profile := profile) pg v valid original))
    (acceptChild : nativeDeviceChecks p256_order_annihilates
      (fun _ => InnerDigestSigning.p256Representative child.inner) pg GT HT
      (v.codec.nativeStatement (v.device.statement child.output) cfg.bx)
      (observedDeviceProof (profile := profile) pg v valid child))
    (compatible : Compatible (observedDeviceProof (profile := profile) pg v valid original).2.2
      (observedDeviceProof (profile := profile) pg v valid child).2.2) :
    let result := nativeDeviceExtract _ _ _ acceptOriginal compatible
    Signing.LateOriginalWin p256XModOrder p256Generator Q
      (fun _ => InnerDigestSigning.p256Representative original.inner)
      (deviceSocketOutcome pg v original result originalLog allLog) ∨ DeviceSocketBreak pg GT HT enrolled result := by
  classical
  obtain ⟨sameStmt, sameFirst⟩ := v.codec.hashIn_inj sameKey
  have childCheck := acceptChild
  rw [sameRep, sameStmt] at childCheck
  have firstMatches : (observedDeviceProof (profile := profile) pg v valid original).1.first =
      (observedDeviceProof (profile := profile) pg v valid child).1.first := by
    simp only [observedDeviceProof, sameStmt, sameFirst]
  have sound := nativeDeviceExtract_point_sound _ _ _ acceptOriginal childCheck firstMatches compatible
  dsimp only
  cases hResult : nativeDeviceExtract _ _ _ acceptOriginal compatible with
  | inr collision =>
    rw [hResult] at sound
    exact Or.inr sound
  | inl result =>
    obtain ⟨openings, sig⟩ := result
    rw [hResult] at sound
    obtain ⟨opensExtracted, verify⟩ := sound
    by_cases differs : ∃ a b, (a, b) ∈ openings.zip enrolled ∧ a ≠ b
    · obtain ⟨a, b, member, different⟩ := differs
      obtain ⟨d, ha, hb⟩ := zip_opens_same opensExtracted opensEnrolled a b member
      exact Or.inr ⟨a, b, member, pedRel_of_opens ha hb different⟩
    · push Not at differs
      have same := eq_of_zip_eq (opensExtracted.length_eq.symm.trans opensEnrolled.length_eq) differs
      have values : openings.map (fun op => op.1.val) = enrollment.issuedLimbs := same ▸ issued
      have encoding : IsDeviceEncoding cfg.bx (openings.map fun op => op.1.val) :=
        values.symm ▸ enrollment.issued
      have coords : p256CanonicalCoordinates Q = some (keyXY cfg.bx (openings.map fun op => op.1.val)) :=
        values.symm ▸ enrollment.publicPoint
      obtain ⟨point, signature⟩ := (verify encoding).atEnrolledKey coords
      exact Or.inl ⟨signingTarget v.device original.output, sig, rfl, rfl, fresh, point, signature⟩

end DeviceBinding.SharedShaReplay
