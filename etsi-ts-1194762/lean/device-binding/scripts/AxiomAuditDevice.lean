-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding
import DeviceBinding.JointDevice
import DeviceBinding.ExecutableCompact
import DeviceBinding.SigningTarget

/-! Run from the package directory after `lake build` with
`lake env lean scripts/AxiomAuditDevice.lean`. Every source module must
be loaded. Check transitive axioms of every declaration owned by it. -/

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  for file in ← (System.FilePath.mk "DeviceBinding").readDir do
    if file.path.extension == some "lean" then
      let modName := Name.str `DeviceBinding (file.path.fileStem.getD "")
      unless env.header.moduleNames.contains modName do
        throwError m!"missing device module {modName}"
  let mut checked : Nat := 0
  let mut modules : Std.HashSet Name := {}
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    unless (`DeviceBinding).isPrefixOf owner do continue
    modules := modules.insert owner
    checked := checked + 1
    for axiomName in ← collectAxioms name do
      unless allowed.contains axiomName do
        throwError m!"{name} in {owner} depends on {axiomName}"
  if checked == 0 then throwError "no device declarations were audited"
  logInfo m!"device axiom audit: {checked} declarations in {modules.size} modules, only propext, Classical.choice and Quot.sound"

#print axioms DeviceBinding.parsedDevice_jointResult
#print axioms DeviceBinding.mixedFirstAcceptingJoint
#print axioms DeviceBinding.deviceWireInnerDigestBridge
#print axioms DeviceBinding.recommendedFourSlotRates
#print axioms DeviceBinding.nativeFourSlotJoint
#print axioms DeviceBinding.Signing.originalWin_le_reduction
#print axioms DeviceBinding.Signing.signingPass_empty
#print axioms DeviceBinding.Signing.signingPass_logged

#print axioms DeviceBinding.Signing.lateOriginalWin_le_reduction
#print axioms DeviceBinding.mixedDeviceExecutableExt_matchSigningTarget
#print axioms DeviceBinding.p256_order_annihilates
#print axioms DeviceBinding.Signing.lateOriginalWin_finiteMachine_le
#print axioms DeviceBinding.Signing.Table.live_fixedTable
#print axioms DeviceBinding.CanonicalFourSlot.application_joint
#print axioms DeviceBinding.Signing.signedPosRun_fixed
#print axioms DeviceBinding.Signing.signedPosRun_budget
#print axioms DeviceBinding.Signing.firstAccepting_average
#print axioms DeviceBinding.CanonicalFourSlot.selectedLateOriginalWin_or_break
#print axioms DeviceBinding.Signing.fixedTapeSchedule_fixed
#print axioms DeviceBinding.Signing.liveSigning_firstAccepting
#print axioms DeviceBinding.Signing.firstAcceptingSigningClient_joint_eq
#print axioms DeviceBinding.p256_usableNonces_lower
#print axioms DeviceBinding.Signing.liveDeviceAuthentication
#print axioms DeviceBinding.Signing.firstAcceptingLiveSigningAdversary_budget
#print axioms DeviceBinding.Signing.starVerifyRun_decorateSignedMixed_native
#print axioms DeviceBinding.CanonicalFourSlot.issuanceAgrees_of_ev3
#print axioms DeviceBinding.CanonicalFourSlot.presentation_singleEnrollment_originalWin_or_break
#print axioms DeviceBinding.CanonicalFourSlot.nativeSigningVerify_registered
#print axioms DeviceBinding.CanonicalFourSlot.livePresentationAuthentication
#print axioms DeviceBinding.CanonicalFourSlot.nativePresentationAuthentication
#print axioms DeviceBinding.nativeLossAtMost64
#print axioms DeviceBinding.CanonicalFourSlot.enrolledIssuerLog_unissued_iff
#print axioms DeviceBinding.CanonicalFourSlot.enrolledIssuerLog_scope
#print axioms DeviceBinding.CanonicalFourSlot.randomKeyPresentationAuthentication
#print axioms DeviceBinding.CanonicalFourSlot.authenticationSigningAdversary_budget
#print axioms DeviceBinding.canonicalDeviceEnrollment
#print axioms DeviceBinding.signingKeyEnrollment
#print axioms DeviceBinding.CanonicalFourSlot.verifiedDeviceNonce
#print axioms DeviceBinding.CanonicalFourSlot.preNonceNativeAuthentication
#print axioms DeviceBinding.CanonicalFourSlot.preNonceSigningAdversary_trial
#print axioms DeviceBinding.CanonicalFourSlot.preNonceSigningAdversary_budget
#print axioms DeviceBinding.CanonicalFourSlot.randomKeyPreNonceNativeAuthentication
#print axioms DeviceBinding.CanonicalFourSlot.randomKeySeparateDeviceAuthentication
#print axioms DeviceBinding.CanonicalFourSlot.separateDeviceSigningAdversary_budget
#print axioms DeviceBinding.PrimitiveDeviceReplies.project_padded
#print axioms DeviceBinding.signedNoncePoint_tv
#print axioms DeviceBinding.deviceSignaturePointAttempt_tv
#print axioms DeviceBinding.deviceSignaturePointAttempt_supported
#print axioms DeviceBinding.cappedDeviceSignaturePoint_tv
#print axioms DeviceBinding.cappedIdealDeviceSignaturePoint_abort
#print axioms DeviceBinding.cappedDeviceSignaturePoint_abort_le
#print axioms DeviceBinding.SignatureRetry.capped_failureMass
#print axioms DeviceBinding.SignatureRetry.eventual_eq_conditional
#print axioms DeviceBinding.SignatureRetry.eventual_univ
#print axioms DeviceBinding.SignatureRetry.capped_eventual_tv
#print axioms DeviceBinding.SignatureRetry.capped_eventual_tendsto
#print axioms DeviceBinding.SignatureRetry.cappedThen_eventual_tv
#print axioms DeviceBinding.SignatureRetry.eventualThen_univ
#print axioms DeviceBinding.SignatureRetry.saltedSignatureWithScale_failure_le
#print axioms DeviceBinding.SignatureRetry.saltedSignatureWithScale_positive_iff
#print axioms DeviceBinding.SharedBitLocalPrivacy.retryBound_of_zeroRepresentativeMass
#print axioms DeviceBinding.SharedBitLocalPrivacy.prepareEventualThen_tv
#print axioms DeviceBinding.SharedBitLocalPrivacy.realEventual_sim_tv
#print axioms DeviceBinding.SharedBitFSPrivacy.realEventualThen_univ
#print axioms DeviceBinding.SharedBitFSPrivacy.realEventual_sim_observer_tv
#print axioms DeviceBinding.transferLocalReal_sim
#print axioms DeviceBinding.transferLocalSim_verify
#print axioms DeviceBinding.transferLocalSim_abort
#print axioms DeviceBinding.OnCurve.localReal_sim
#print axioms DeviceBinding.OnCurve.localSim_verify
#print axioms DeviceBinding.transferObservedReal_sim
#print axioms DeviceBinding.transferObservedSim_verify
#print axioms DeviceBinding.sharedBitTransferSelection_eq
#print axioms DeviceBinding.sharedBitSignatureTransfer_tv
#print axioms DeviceBinding.PointAdditionPrivacy.real_sim
#print axioms DeviceBinding.PointAdditionPrivacy.sim_verify
#print axioms DeviceBinding.smResponseScalar_tv
#print axioms DeviceBinding.smResponseScalar_supported
#print axioms DeviceBinding.SMPrivacy.real_sim_tv
#print axioms DeviceBinding.SMPrivacy.sharedBitRounds_tv
#print axioms DeviceBinding.SMPrivacy.sharedBitRound_verify
#print axioms DeviceBinding.LinkSMPrivacy.real_sim_tv
#print axioms DeviceBinding.LinkSMPrivacy.signing_implies_link
#print axioms DeviceBinding.LinkSMPrivacy.sim_verify
#print axioms DeviceBinding.sharedBitSimulatedBody_verifies
#print axioms DeviceBinding.idealNoncePoint_atom_le
#print axioms DeviceBinding.cappedDeviceSignaturePoint_supported
#print axioms DeviceBinding.cappedSignaturePriorRoot_hit_le
#print axioms DeviceBinding.transferPreparedTomFirst_collision_le
#print axioms DeviceBinding.prepareTransferTomFirsts_collision_le
#print axioms DeviceBinding.deviceSignatureAttemptWithScale_projection
#print axioms DeviceBinding.cappedDeviceSignatureWithScale_projection
#print axioms DeviceBinding.cappedDeviceSignatureWithScale_supported
#print axioms DeviceBinding.SMPrivacy.prepare_finalize
#print axioms DeviceBinding.LinkSMPrivacy.prepare_finalize
#print axioms DeviceBinding.prepareTransferSets_finalize
#print axioms DeviceBinding.SharedBitLocalPrivacy.admitted_of_enrollment
#print axioms DeviceBinding.SharedBitLocalPrivacy.real_sim_tv
#print axioms DeviceBinding.SharedBitLocalPrivacy.real_eq_prepared
#print axioms DeviceBinding.RootProgramming.drive_true_eq_lazy
#print axioms DeviceBinding.RootProgramming.drive_programmed_tv
#print axioms DeviceBinding.prepareTransferSets_marker_collision_le
#print axioms DeviceBinding.SharedBitFSPrivacy.real_eq_cachedTape
#print axioms DeviceBinding.SharedBitFSPrivacy.real_programmedTape_tv
#print axioms DeviceBinding.SharedBitFSPrivacy.real_sim_tv
#print axioms DeviceBinding.SharedBitFSPrivacy.real_sim_observer_tv
#print axioms DeviceBinding.cappedIdealDeviceSignaturePoint_supported
#print axioms DeviceBinding.transferSetSelect_success
#print axioms DeviceBinding.SharedBitLocalPrivacy.sim_success_verifies
#print axioms DeviceBinding.SharedBitFSPrivacy.sim_success_verifies
#print axioms DeviceBinding.SharedBitWirePrivacy.encodeView_eq_proof
#print axioms DeviceBinding.SharedBitWirePrivacy.proofAddress_eq_canonical
#print axioms DeviceBinding.SharedBitWirePrivacy.sim_success_bytes
#print axioms DeviceBinding.SharedBitWirePrivacy.proofBytes_observer_tv
#print axioms DeviceBinding.RootProgramming.lazy_sampleable_irrel
#print axioms DeviceBinding.SeparateLookup.drive_comp
#print axioms DeviceBinding.SharedBitFSPrivacy.separateProve_root_bound
#print axioms DeviceBinding.SharedBitFSPrivacy.separateProve_deriv_bound
#print axioms DeviceBinding.SharedBitFSPrivacy.separate_real_sim_tv
#print axioms DeviceBinding.SharedBitFSPrivacy.separate_prequeries_real_sim_tv
#print axioms DeviceBinding.SharedBitWirePrivacy.tailBytes_sizes
#print axioms DeviceBinding.SharedBitWirePrivacy.encodeProof_size
#print axioms DeviceBinding.SharedBitWirePrivacy.proofBytes_separate_tv
#print axioms DeviceBinding.SharedCorePresentationPrivacy.holderOpenings_eq_publicCommitments
#print axioms DeviceBinding.SharedCorePresentationPrivacy.holderEnvelope_eq
#print axioms DeviceBinding.SharedCorePresentationPrivacy.device_admitted_at_core
#print axioms DeviceBinding.SharedCorePresentationPrivacy.device_stage_tv
#print axioms DeviceBinding.SharedCorePresentationPrivacy.joint_presentation_tv
#print axioms DeviceBinding.SharedCorePresentationPrivacy.distinct_public_projection_tv
#print axioms DeviceBinding.BbsVectorPrivacy.recoverFirst_respond
#print axioms DeviceBinding.BbsVectorPrivacy.localReal_sim
#print axioms DeviceBinding.BbsVectorPrivacy.rawCommit_eager_eq
#print axioms DeviceBinding.BbsVectorPrivacy.rawAttemptAt_eq
#print axioms DeviceBinding.BbsVectorPrivacy.prove_eq
#print axioms DeviceBinding.BbsDevicePresentationPrivacy.corePrefix_eq
#print axioms DeviceBinding.BbsDevicePresentationPrivacy.withDate_eq
#print axioms DeviceBinding.BbsDevicePresentationPrivacy.bbsDevice_tv
#print axioms DeviceBinding.BbsDevicePresentationPrivacy.bbsDateDevice_tv
#print axioms DeviceBinding.BbsVectorPrivacy.proveFromTape_uniform
#print axioms DeviceBinding.BbsDeviceWordPrivacy.holderIndex_card
#print axioms DeviceBinding.BbsDeviceWordPrivacy.decodeHolderTape_uniform
#print axioms DeviceBinding.BbsDeviceWordPrivacy.coreFromTape_uniform
#print axioms DeviceBinding.BbsDeviceWordPrivacy.core48octets_tv
#print axioms DeviceBinding.BbsDeviceWordPrivacy.bbsDevice48octets_tv
#print axioms DeviceBinding.SharedCorePresentationPrivacy.realWithEventualDevice_univ
#print axioms DeviceBinding.SharedCorePresentationPrivacy.holder_retry_tv
#print axioms DeviceBinding.SharedCorePresentationPrivacy.eventual_device_stage_tv
#print axioms DeviceBinding.SharedCorePresentationPrivacy.eventual_holders_tv_of_capped
#print axioms DeviceBinding.BbsDevicePresentationPrivacy.bbsDateDevice_eventual_tv
#print axioms DeviceBinding.BbsDeviceWordPrivacy.bbsDevice48octets_eventual_tv
#print axioms Socket.wordResidue_48octetTape_tv
