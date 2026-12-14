-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1PriorStages

/-! # Registered wallet privacy after a finite history of mixed queries -/

namespace DeviceBinding.AcceptedTranscript.G1.PublicParameters

open G9 CanonicalFourSlot G2 Socket OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000

variable {L N U k limbs : Nat} {base : BbsEphRequest limbs N L}
variable {date : DateRangePortConfig N} {pm : PolynomialPseudonymPortConfig N k}
variable {ctx : RegisteredFrameContext base date pm} (pub : PublicParameters ctx U)

private theorem transport_cover {n : Nat} {cfg : TransferConfig} (count : n = limbs)
    (start : MixedTable limbs cfg) (prior : PriorAddresses) (cover : prior.Covers start) :
    prior.Covers (transportTable count start) := by
  subst n
  exact cover

private theorem projection_extends (nym : BlsG1) {n : Nat} (count : n = limbs)
    (start : MixedTable limbs base.transfer)
    (z : Option (Transcript L N k n) × MixedTable n base.transfer)
    (kept : ExtendsTable (transportTable count start) z.2) :
    ExtendsTable start (wireProjection ctx nym count z).2 := by
  subst n
  exact kept

private theorem priorRealNext_extends (start : MixedTable limbs base.transfer) (w : PrivateCredential L)
    (prepared : Option ((Fin N → BlsG1) × (Fin N → BLSScalar)))
    {out : WireObservation limbs base.transfer}
    (ho : out ∈ support (pub.priorRealNext start w prepared)) : ExtendsTable start out.2 := by
  rcases prepared with _ | ⟨D, r⟩
  · rw [priorRealNext, support_pure, Set.mem_singleton_iff] at ho
    rw [ho]
    exact fun _ _ present => present
  · erw [priorRealNext, support_map] at ho
    obtain ⟨z, hz, rfl⟩ := ho
    exact projection_extends (ctx := ctx) _ _ start z
      (registeredReal_preserves_prior (pub.holder w r D) _ hz)

/-- All prior replies survive the real wallet, including preparation
failure, stage aborts and failure of the final byte projection. -/
theorem walletAfter_extends (start : MixedTable limbs base.transfer) (w : PrivateCredential L)
    {out : WireObservation limbs base.transfer} (ho : out ∈ support (pub.walletAfter start w)) :
    ExtendsTable start out.2 := by
  unfold walletAfter holderPreparationWide holderPreparationWithBlindings at ho
  obtain ⟨_, _, hnext⟩ := (mem_support_bind_iff _ _ _).mp ho
  exact pub.priorRealNext_extends start w _ hnext

/-- Keeping the input answers is an exact identity on the real experiment. -/
private theorem walletAfter_keepHistory (start : MixedTable limbs base.transfer) (w : PrivateCredential L) :
    (keepHistory start <$> pub.walletAfter start w) = pub.walletAfter start w := by
  rw [map_eq_bind_pure_comp]
  conv_rhs => rw [← bind_pure (pub.walletAfter start w)]
  exact OracleComp.bind_congr_of_forall_mem_support _ fun z hz =>
    congrArg pure (keepHistory_eq start z (pub.walletAfter_extends start w hz))

/-- The extra scalar cost depends on the three per-slot cover sizes.
The two additional device terms bound prior hits for the signing point.
Local device simulation and within-presentation collisions are in `stageLoss`. -/
noncomputable def priorStageLoss (prior : PriorAddresses) : ℝ≥0∞ :=
  pub.stageLoss +
    ((↑(prior.bbs.card + prior.date.card + prior.nym.card) : ℝ≥0∞) * (blsOrder : ℝ≥0∞)⁻¹ +
      ((prior.device.length : ℝ≥0∞) / ((p256Order - 5 : Nat) : ℝ≥0∞) +
        pub.deviceCap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞))))

private theorem priorStageLoss_eq (w : PrivateCredential L) (r : Fin N → BLSScalar)
    (D : Fin N → BlsG1) (prior : PriorAddresses) :
    registeredPriorLoss (pub.holder w r D) prior = pub.priorStageLoss prior := by
  simp only [registeredPriorLoss, FourEntryHolderConfig.bbsPriorSimulationLoss,
    SharedBitFSPrivacy.rootLoss, priorStageLoss, stageLoss, SharedBitFSPrivacy.candidateCollisionLoss,
    holder, pointContext, RegisteredFrameContext.deviceContext, Nat.cast_add, add_mul]
  ac_rfl

private theorem priorStages_match (w : PrivateCredential L) (r : Fin N → BLSScalar) (D : Fin N → BlsG1)
    (points : (pub.issued w r).core.points base.pedersen = D) (disclosed : pub.disclosedMatches w)
    (nym : pub.nymMatches w) :
    registeredStagePublic (pub.holder w r D) = pub.stages D := by
  have hb := pub.corePublic_match w r D points disclosed
  have hd := pub.datePublic_match w r D points
  have hp := pub.pseudonymPublic_match w r D points nym
  unfold registeredStagePublic stages
  congr 1

/-- Honest-issuer simulation of a complete presentation after an arbitrary
covered mixed table, with all prior answers retained. Disclosed values and
the scoped pseudonym are public. The view includes aborts and the full
final table, and the simulator has no access to the private credential. -/
theorem registeredFourEntryPrivacyAfter (w : PrivateCredential L) (x : BLSScalar)
    (disclosed : pub.disclosedMatches w) (nym : pub.nymMatches w) (admission : pub.admitted w x)
    (hHT : tomHT ≠ 0) (hEntries : 0 < limbs * base.transfer.reps)
    (start : MixedTable limbs base.transfer) (prior : PriorAddresses) (cover : prior.Covers start) :
    viewDistance (pub.walletAfter start w) (pub.simulatorAfter start x) ≤
      preparationSamplerLoss N + pub.priorStageLoss prior := by
  rw [simulatorAfter, ← pub.walletAfter_keepHistory start w]
  refine (project_tv (keepHistory start) _ _).trans ?_
  let position := (atNonce base ctx.request.nonce).bbsPortRequest.indexes
  apply holderPreparationWide_public_tv base.pedersen pub.cyclic w.messages position
  · rw [show pub.priorRealNext start w none = pub.priorSimNext start x none from rfl, viewDistance_same]
    exact bot_le
  · intro D clean
    let r := recoverBlindings base.pedersen pub.cyclic w.messages position D
    let h := pub.holder w r D
    have points : (pub.issued w r).core.points base.pedersen = D :=
      points_recover base.pedersen pub.cyclic _ _ _
    have validHolder := admission r
    rw [points] at validHolder
    have count : h.deviceContext.stmt.commitments.length = limbs := ctx.deviceContext_length D _ _ _
    have entries : 0 < h.deviceContext.stmt.commitments.length * base.transfer.reps := count.symm ▸ hEntries
    have compare := registeredReal_prior_sim_tv h (registeredStagePublic h).bbsBase x (validHolder clean)
      hHT entries base.width (transportTable count start) prior (transport_cover count start prior cover)
    have stage := pub.priorStages_match w r D points disclosed nym
    change viewDistance (wireProjection ctx h.pseudonymStatement.nym count <$> _)
      (pub.priorSimBytes start (pub.stages D) x) ≤ _
    rw [← stage]
    unfold priorSimBytes
    split
    · rw [show h.pseudonymStatement.nym = pub.nym from nym]
      exact ((project_tv (wireProjection ctx pub.nym count) _ _).trans compare).trans_eq
        (pub.priorStageLoss_eq w r D prior)
    · rename_i wrong
      exact (wrong count).elim

end DeviceBinding.AcceptedTranscript.G1.PublicParameters
