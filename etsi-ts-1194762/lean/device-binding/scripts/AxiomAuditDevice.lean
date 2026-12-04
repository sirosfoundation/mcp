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
#print axioms DeviceBinding.InnerDigestSigning.p256Representative_val
#print axioms DeviceBinding.InnerDigestSigning.signingStep
#print axioms DeviceBinding.InnerDigestSigning.innerCall_budget
#print axioms DeviceBinding.InnerDigestSigning.liveBridge
#print axioms DeviceBinding.InnerDigestLogical.eager_out
#print axioms DeviceBinding.InnerDigestLogical.logical_out
#print axioms DeviceBinding.InnerDigestLogical.liveLogicalBridge
#print axioms DeviceBinding.InnerDigestLogical.logical_fixed
#print axioms DeviceBinding.InnerDigestNative.forwardSigning
#print axioms DeviceBinding.InnerDigestNative.forward_budget
#print axioms DeviceBinding.InnerDigestNative.withVerifier_budget
#print axioms DeviceBinding.InnerDigestNative.original_le_fixedLogical
#print axioms DeviceBinding.InnerDigestNative.forwardOpen_fixed
#print axioms DeviceBinding.InnerDigestNative.restoreOpen_fixed
#print axioms DeviceBinding.InnerDigestNative.decorateOpen_fixed
#print axioms DeviceBinding.nativeDeviceExt_congr_hash
#print axioms DeviceBinding.CanonicalFourSlot.accRun_congr_message_hash
#print axioms DeviceBinding.CanonicalFourSlot.selectedDeviceResult_congr_message_hash
#print axioms DeviceBinding.Signing.DigestReplay.fromOpen_fixed
#print axioms DeviceBinding.CanonicalFourSlot.nativeSigningAdversaryOpen_fixed
#print axioms DeviceBinding.Signing.ReplayAuxiliary.tapeCountOpen_fixed
#print axioms DeviceBinding.CanonicalFourSlot.nativeBreakOpen_fixed
#print axioms DeviceBinding.CanonicalFourSlot.nativeStrongOpen_fixed
#print axioms DeviceBinding.InnerDigestNative.scoredFixed_eq_baseline
#print axioms DeviceBinding.CanonicalFourSlot.randomKeySharedPreNonceVerify_le_logical
#print axioms DeviceBinding.CanonicalFourSlot.scoredFixedRegistered_eq_separate
#print axioms DeviceBinding.DigestReplayCoverage.original_never_selects_replay_message
#print axioms DeviceBinding.DigestReplayCoverage.tuple_can_select_replay_message
#print axioms DeviceBinding.Signing.DigestReplay.accessProgram_lazy_fixed
#print axioms DeviceBinding.Signing.ReplayAuxiliary.signedStarPass_fixed
#print axioms DeviceBinding.Signing.ReplayAuxiliary.client_fixed
#print axioms DeviceBinding.Signing.ReplayAuxiliary.openOriginal_fixed
#print axioms DeviceBinding.Signing.ReplayAuxiliary.openCapped_fixed
#print axioms DeviceBinding.Signing.ReplayAuxiliary.firstAcceptingOpen_fixed
#print axioms DeviceBinding.Signing.ReplayAuxiliary.client_auxBudget
#print axioms DeviceBinding.SharedShaXmd.b0Key_ne_blockKey_normalized
#print axioms DeviceBinding.SharedShaXmd.blockKeys_round_ne
#print axioms DeviceBinding.SharedShaXmd.toFieldWord_output_val
#print axioms DeviceBinding.SharedShaXmd.nativeExpand_fixed
#print axioms DeviceBinding.SharedShaXmd.programExpansion_succeeds_iff
#print axioms DeviceBinding.SharedShaXmd.expand_fixed
#print axioms DeviceBinding.SharedShaXmd.programExpansion_consistent
#print axioms DeviceBinding.SharedShaXmd.programExpansion_recomputed
#print axioms DeviceBinding.SharedShaXmd.checkShared_certain
#print axioms DeviceBinding.SharedShaXmd.checkIndependent_probability
#print axioms DeviceBinding.CanonicalFourSlot.registeredSharedBreakOpen_fixed
#print axioms DeviceBinding.CanonicalFourSlot.registeredSharedStrongOpen_fixed
#print axioms DeviceBinding.CanonicalFourSlot.randomKeySharedDeviceAuthentication_lazy
#print axioms DeviceBinding.CanonicalFourSlot.randomKeySharedDeviceAuthentication_prefilled
#print axioms DeviceBinding.CanonicalFourSlot.forwardedSharedDigestSigningAdversary_budget
#print axioms DeviceBinding.DerivedAuxiliary.separateSignedVerify_live
#print axioms DeviceBinding.Signing.DigestReplay.fixedProgram
#print axioms DeviceBinding.Signing.DigestReplay.lazyReplay_fixed
#print axioms DeviceBinding.Signing.DigestReplay.fixedStrongProgram
#print axioms DeviceBinding.Signing.DigestReplay.lazyStrongProgram_fixed
#print axioms DeviceBinding.Signing.DigestReplay.strongProgram_budget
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

#print axioms DeviceBinding.SharedShaXmd.blockKey_digest_injective
#print axioms DeviceBinding.SharedShaXmd.blockKey_digest_xor_injective
#print axioms DeviceBinding.SharedShaXmd.programmedWith_failure_iff
#print axioms DeviceBinding.SharedShaXmd.lazyExpansion_tape
#print axioms DeviceBinding.SharedShaXmd.priorHit_bound
#print axioms DeviceBinding.SharedShaXmd.lazyExpansion_programmed_tv
#print axioms DeviceBinding.SharedShaXmd.programmedExpansion_uniformTarget
#print axioms DeviceBinding.SharedShaXmd.programTarget_success
#print axioms DeviceBinding.SharedShaXmd.lazyExpansion_target_context_tv

#print axioms DeviceBinding.SharedShaXmd.runPublic_cover
#print axioms DeviceBinding.SharedShaXmd.expand_queryBound
#print axioms DeviceBinding.SharedShaXmd.publicPrefix_target_tv
#print axioms DeviceBinding.SharedShaXmd.evalPublicAddress_registered_scalar
#print axioms DeviceBinding.SharedShaXmd.evalPublicAddress_device
#print axioms DeviceBinding.SharedShaXmd.registeredScalar_publicPrefix_tv

#print axioms DeviceBinding.SharedShaXmd.programmedWith_cover
#print axioms DeviceBinding.SharedShaXmd.programTarget_cover
#print axioms DeviceBinding.SharedShaXmd.lazyExpansion_cover
#print axioms DeviceBinding.SharedShaXmd.sampledPayload_b0_hit_le
#print axioms DeviceBinding.SharedShaXmd.sampledPayload_target_tv
#print axioms DeviceBinding.SharedShaXmd.lazyRegisteredScalar_cover
#print axioms DeviceBinding.SharedShaXmd.programmedRegisteredScalar_cover
#print axioms DeviceBinding.SharedShaXmd.registeredScalar_sampledPayload_tv
#print axioms DeviceBinding.SharedShaXmd.registeredScalar_uniformPayload_tv

#print axioms DeviceBinding.SharedShaXmd.programmedExpansion_cachedB0_failure
#print axioms DeviceBinding.SharedShaXmd.runSchedule_ordinary_eq
#print axioms DeviceBinding.SharedShaXmd.scheduleLoss_eq_sum
#print axioms DeviceBinding.SharedShaXmd.scheduleLoss_le
#print axioms DeviceBinding.SharedShaXmd.runSchedule_tv
#print axioms DeviceBinding.SharedShaXmd.runSchedule_fresh_tv
#print axioms DeviceBinding.SharedShaXmd.publicSchedule_pr_le_fresh

#print axioms DeviceBinding.Signing.Table.fixedTableFrom
#print axioms DeviceBinding.SharedShaXmd.p7Probe_budget
#print axioms DeviceBinding.SharedShaXmd.sharedScalarProbe_registered
#print axioms DeviceBinding.SharedShaXmd.sharedScalarProbe_certain
#print axioms DeviceBinding.SharedShaXmd.original_probe_bound
#print axioms DeviceBinding.SharedShaXmd.registeredP7_recomputation_gap
#print axioms DeviceBinding.CanonicalFourSlot.registeredSharedCallbacks_fromCache

#print axioms DeviceBinding.SharedShaXmd.readRegisteredB0_spec
#print axioms DeviceBinding.SharedShaXmd.eagerClientWith_fromCache
#print axioms DeviceBinding.SharedShaXmd.runAuthenticationSha_tv_bound
#print axioms DeviceBinding.SharedShaXmd.authenticationSha_pr_le_program
#print axioms DeviceBinding.SharedShaXmd.readAuthenticationB0_spec
#print axioms DeviceBinding.SharedShaReplay.runClient_sign_cached
#print axioms DeviceBinding.SharedShaReplay.runClient_observed_sha
#print axioms DeviceBinding.SharedShaReplay.lateProgram_run
#print axioms DeviceBinding.SharedShaReplay.registeredCapped
#print axioms DeviceBinding.SharedShaReplay.registeredOriginal
#print axioms DeviceBinding.SharedShaXmd.programTarget_public_requery
#print axioms DeviceBinding.SharedShaXmd.programTarget_refusal_le
#print axioms DeviceBinding.SharedShaXmd.targetClient_lazy
#print axioms DeviceBinding.SharedShaXmd.publicSha_externalTargets
#print axioms DeviceBinding.SharedShaXmd.targetClient_queryBound
#print axioms DeviceBinding.SharedShaXmd.liftScalar_joint
#print axioms DeviceBinding.SharedShaXmd.targetFromScalar_reduces
#print axioms DeviceBinding.SharedShaReplay.registeredPublicSha_pr_le_target
#print axioms DeviceBinding.SharedShaReplay.replayStrongSha_target_pr_le_public
#print axioms DeviceBinding.SharedShaReplay.readBinding_spec
#print axioms DeviceBinding.SharedShaReplay.readTransfer_spec
#print axioms DeviceBinding.SharedShaReplay.directAddress_injective
#print axioms DeviceBinding.SharedShaReplay.directAddress_not_block
#print axioms DeviceBinding.SharedShaReplay.externalLateAdversary_fixed
#print axioms DeviceBinding.SharedShaReplay.compileFixed_immutableSigner
#print axioms DeviceBinding.SharedShaReplay.registeredScore_eq_setting
#print axioms DeviceBinding.SharedShaReplay.lateProgram_original_le_full
#print axioms DeviceBinding.SharedShaReplay.registeredOriginal_sha_budget
#print axioms DeviceBinding.SharedShaReplay.strongProgram_sha_budget
#print axioms DeviceBinding.SharedShaReplay.publicRaw_directRoles
#print axioms DeviceBinding.SharedShaReplay.targetStrongExperiment_eq
#print axioms DeviceBinding.SharedShaReplay.fixedTargetSigningAdversary_signBudget
#print axioms DeviceBinding.SharedShaReplay.externalTargetAdversary_wordBudget
#print axioms DeviceBinding.SharedShaReplay.externalRepresentativeLate_messageWin_le_strong_plus_alias
#print axioms DeviceBinding.SharedShaReplay.ordinarySha_representative_birthday
#print axioms DeviceBinding.SharedShaReplay.lateProgram_log_and_candidate_coverage
#print axioms DeviceBinding.SharedShaReplay.lateProgram_ordinary_representative_alias_le
#print axioms DeviceBinding.SharedShaReplay.JointRouter.jointClient_lazy
#print axioms DeviceBinding.SharedShaReplay.JointRouter.publicSha_jointTargets
#print axioms DeviceBinding.SharedShaReplay.JointRouter.jointClient_queryBound
#print axioms DeviceBinding.SharedShaReplay.immutableTargetRun_agrees
#print axioms DeviceBinding.SharedShaReplay.targetRegisteredOriginal_agrees
#print axioms DeviceBinding.SharedShaReplay.targetStrongTrial_agrees
#print axioms DeviceBinding.SharedShaReplay.deviceMessage_preserved
#print axioms DeviceBinding.SharedShaReplay.deviceMessage_final_cached
#print axioms DeviceBinding.SharedShaXmd.targetClient_read_cell
#print axioms DeviceBinding.SharedShaReplay.FieldRole.read_spec
#print axioms DeviceBinding.SharedShaReplay.JointRouter.targetFromNative_fresh
#print axioms DeviceBinding.SharedShaReplay.externalRepresentativeLate_fusion_fixed
#print axioms DeviceBinding.SharedShaReplay.auditedLateRaw_representative_alias_le
#print axioms DeviceBinding.SharedShaReplay.immutableTargetRun_compiler_agrees
#print axioms DeviceBinding.SharedShaReplay.registeredPositional_accepts
#print axioms DeviceBinding.SharedShaReplay.registeredPositionalStrong_agrees
#print axioms DeviceBinding.SharedShaReplay.JointRouter.viaNative_lazy
#print axioms DeviceBinding.SharedShaReplay.JointRouter.publicSha_nativeTargets
#print axioms DeviceBinding.SharedShaReplay.registeredPositionalStrong_closed
#print axioms DeviceBinding.SharedShaReplay.lateProgram_original_le_identityRepresentative
#print axioms DeviceBinding.SharedShaReplay.lateProgram_original_le_lazyIdentityRepresentative
#print axioms DeviceBinding.SharedShaReplay.lazyRepresentativeAdversary_signBudget
#print axioms DeviceBinding.SharedShaReplay.registeredPass_sharedSnapshot_noDeviceFork
#print axioms DeviceBinding.SharedShaReplay.SigningRead.priorAgreement_requires_cached
#print axioms DeviceBinding.SharedShaReplay.SigningRead.comparison
#print axioms DeviceBinding.SharedShaReplay.SigningRead.virtualWin_le_byteForge
#print axioms DeviceBinding.SharedShaReplay.SigningRead.byteForger_signBudget
#print axioms DeviceBinding.SharedShaReplay.ProtectedMessages.liveSigner_sharedSHA
#print axioms DeviceBinding.SharedShaReplay.ProtectedMessages.programTarget_preserves
#print axioms DeviceBinding.SharedShaReplay.PublicSigning.fixed_eq
#print axioms DeviceBinding.SharedShaReplay.PublicSigning.trial_eq_fixed_mixture
#print axioms DeviceBinding.SharedShaReplay.PublicSigning.randomKey_recovered_le_byteTrial
#print axioms DeviceBinding.SharedShaReplay.ProtectedMessages.liveSigner_protected_fresh
#print axioms DeviceBinding.SharedShaReplay.ProtectedMessages.liveSigner_protected_readback
#print axioms DeviceBinding.SharedShaReplay.ProtectedMessages.programTarget_overlay
#print axioms DeviceBinding.SharedShaReplay.ProtectedMessages.unrestrictedSigner_outside_iff
#print axioms DeviceBinding.SharedShaReplay.JointRouter.jointClient_cacheAgreement
#print axioms DeviceBinding.SharedShaReplay.JointRouter.programTarget_readExpanded_other
#print axioms DeviceBinding.SharedShaReplay.JointRouter.lazyExpansion_readExpanded_other
#print axioms DeviceBinding.SharedShaReplay.JointRouter.jointClient_anchorCoverage
#print axioms DeviceBinding.SharedShaReplay.JointRouter.jointClient_firstAnchor
#print axioms DeviceBinding.SharedShaReplay.registeredPass_binding_snapshot
#print axioms DeviceBinding.SharedShaReplay.afterBinding_firstFork
#print axioms DeviceBinding.SharedShaReplay.firstBindingFork_signerMismatch
#print axioms DeviceBinding.SharedShaReplay.PublicSigning.jointTargets_recovered_le_byteTrial
#print axioms DeviceBinding.SharedShaReplay.registeredScore_implies_deviceSocket
#print axioms DeviceBinding.SharedShaReplay.deviceSocket_openings_of_core
#print axioms DeviceBinding.SharedShaReplay.deviceSocket_lateOriginalWin_or_break
#print axioms DeviceBinding.SharedShaReplay.ProtectedMessages.publicThenSign_protected_fresh
#print axioms DeviceBinding.SharedShaReplay.ShakeProjection.publicShake_lazy
#print axioms DeviceBinding.SharedShaReplay.ShakeProjection.projectedVerifier_eagerLazy
#print axioms DeviceBinding.SharedShaReplay.ShakeProjection.readDeviceAnswer_fixed_smBit
#print axioms DeviceBinding.SharedShaReplay.ShakeProjection.publicRead_nativeReadback
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.issuance_case_split
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.not_enrolled_split
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.preNonceDraw_scope
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.enrolled_registered_bound_of_issuanceSplit
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.enrolled_registered_bound_preNonce
#print axioms DeviceBinding.SharedShaReplay.EagerRestrict.eagerTable_comp
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.sha_bbsOutside
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.jointOutputs_at
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.bbs_raw_few_partners
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.bbs_pair_or_collision
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.bbs_search_miss
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.bbsSearch_record
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.bbsSearch_miss
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.enrolled_registered_bound_of_bbsReplay
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.enrolled_registered_bound_of_bbsReplay_preNonce
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.mix_rate_const
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.registeredScore_at
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.policyForward_world
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.preNonceAdversary_world
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.adv_forge_preNonce
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.adv_key_preNonce
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.adv_rel_preNonce
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.forgeOutput_wins
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.keyOutput_wins
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.relOutput_wins
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.enrolled_registered_bound_of_preNonceIssuance
