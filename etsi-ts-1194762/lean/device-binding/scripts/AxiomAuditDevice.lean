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

#print axioms DeviceBinding.AcceptedTranscript.readCore_provenance
#print axioms DeviceBinding.AcceptedTranscript.readSelectedCredential_origin
#print axioms DeviceBinding.AcceptedTranscript.readCredential_selection
#print axioms DeviceBinding.AcceptedTranscript.checkCredentialScope_spec
#print axioms DeviceBinding.AcceptedTranscript.readCredentialFields_frame
#print axioms DeviceBinding.AcceptedTranscript.readCredentialFields_frame_of_length
#print axioms DeviceBinding.AcceptedTranscript.readEnvelope_frame
#print axioms DeviceBinding.AcceptedTranscript.readCredentialFields_reframe
#print axioms DeviceBinding.AcceptedTranscript.readEnvelope_reframe
#print axioms DeviceBinding.AcceptedTranscript.readSelectedCredential_frame
#print axioms DeviceBinding.AcceptedTranscript.readMessageFields_frame
#print axioms DeviceBinding.AcceptedTranscript.readCredentialHeader_frame
#print axioms DeviceBinding.AcceptedTranscript.readDisclosures_frame
#print axioms DeviceBinding.AcceptedTranscript.readDisclosures_ascending
#print axioms DeviceBinding.AcceptedTranscript.readParsedMessage_provenance
#print axioms DeviceBinding.AcceptedTranscript.readParsedMessage_selectedCredential
#print axioms DeviceBinding.AcceptedTranscript.requestLayout_spec
#print axioms DeviceBinding.AcceptedTranscript.retainedStatement_wiring
#print axioms DeviceBinding.AcceptedTranscript.retainedStatement_selectedCredential
#print axioms DeviceBinding.AcceptedTranscript.preNonceVerifier_nonce
#print axioms DeviceBinding.AcceptedTranscript.preNonceVerifier_positions
#print axioms DeviceBinding.AcceptedTranscript.preNonceVerifier_coreDecoded
#print axioms DeviceBinding.AcceptedTranscript.preNonceVerifier_socket_wired

#print axioms DeviceBinding.AcceptedTranscript.readP256Compressed_sound
#print axioms DeviceBinding.AcceptedTranscript.tomBasePrime_prime
#print axioms DeviceBinding.AcceptedTranscript.readTomCompressed_sound
#print axioms DeviceBinding.AcceptedTranscript.readTomCompressed_canonical
#print axioms DeviceBinding.AcceptedTranscript.tomGT_order
#print axioms DeviceBinding.AcceptedTranscript.tomHT_order
#print axioms DeviceBinding.AcceptedTranscript.tom_order_annihilates
#print axioms DeviceBinding.AcceptedTranscript.tom_smul_eq_nsmul
#print axioms DeviceBinding.AcceptedTranscript.blsBasePrime_prime
#print axioms DeviceBinding.AcceptedTranscript.readBlsG1_checked
#print axioms DeviceBinding.AcceptedTranscript.readBlsIssuerKey_checked
#print axioms DeviceBinding.AcceptedTranscript.encodeBlsG2Point_injective
#print axioms DeviceBinding.AcceptedTranscript.readBlsIssuerKey_eq_of_encode
#print axioms DeviceBinding.AcceptedTranscript.WirePorts.credentialScope_issuerPoint
#print axioms DeviceBinding.AcceptedTranscript.WirePorts.presentation_issuerPoint
#print axioms DeviceBinding.AcceptedTranscript.readBlsCore_encodePoints
#print axioms DeviceBinding.AcceptedTranscript.ConcreteRetainedEPH.blsInputs_exact
#print axioms DeviceBinding.AcceptedTranscript.retainConcreteAnnexEPH_proof
#print axioms DeviceBinding.AcceptedTranscript.retainConcreteAnnexEnvelope_original
#print axioms DeviceBinding.AcceptedTranscript.WirePorts.verifierReadsConcreteEnvelope
#print axioms DeviceBinding.AcceptedTranscript.concreteScopedWireLiveCredentialAuthentication
#print axioms DeviceBinding.AcceptedTranscript.checkConcreteEPH_iff
#print axioms DeviceBinding.AcceptedTranscript.readAnnexPresentation_exact
#print axioms DeviceBinding.AcceptedTranscript.readBbsCommitmentBytes_exact
#print axioms DeviceBinding.AcceptedTranscript.readBbsProofWords_exact
#print axioms DeviceBinding.AcceptedTranscript.readBbsVerifierInput_original
#print axioms DeviceBinding.AcceptedTranscript.checkBbsVerifierInput_iff
#print axioms DeviceBinding.AcceptedTranscript.checkRetainedBbs_iff
#print axioms DeviceBinding.AcceptedTranscript.readBlsG1_relax_identity
#print axioms DeviceBinding.AcceptedTranscript.readVector_refines
#print axioms DeviceBinding.AcceptedTranscript.transcriptDifference_rel
#print axioms DeviceBinding.AcceptedTranscript.extractBbsCore_sound
#print axioms DeviceBinding.AcceptedTranscript.readBbsVerifierInput_commitmentPoints
#print axioms DeviceBinding.AcceptedTranscript.checkBbsAndEph_extracts
#print axioms DeviceBinding.AcceptedTranscript.encodeBlsG1Point_injective
#print axioms DeviceBinding.AcceptedTranscript.bbsPortPayload_inj
#print axioms DeviceBinding.AcceptedTranscript.bbsPortFs_pair
#print axioms DeviceBinding.AcceptedTranscript.bbsScalarCorePort
#print axioms DeviceBinding.AcceptedTranscript.readBbsVerifierInput_fitsPort
#print axioms DeviceBinding.AcceptedTranscript.readBbsVerifierInput_portAccepts
#print axioms DeviceBinding.AcceptedTranscript.RetainedPresentationEPH.read_scopeIssuer
#print axioms DeviceBinding.AcceptedTranscript.readBbsEphOutput_of_combined
#print axioms DeviceBinding.AcceptedTranscript.bbsEphPreNonceVerifier_coreDecoded
#print axioms DeviceBinding.AcceptedTranscript.bbsEphPreNonceVerifier_positions
#print axioms DeviceBinding.AcceptedTranscript.bbsEphPreNonceVerifier_keys
#print axioms DeviceBinding.AcceptedTranscript.bbsEphPreNonceVerifier_wired
#print axioms DeviceBinding.AcceptedTranscript.bbsEphPreNonceVerifier_nativeAccepts_iff
#print axioms DeviceBinding.AcceptedTranscript.RetainedPresentationEPH.original
#print axioms DeviceBinding.AcceptedTranscript.WirePorts.verifierReadsPresentation
#print axioms DeviceBinding.AcceptedTranscript.readBindingTailPoints_provenance
#print axioms DeviceBinding.AcceptedTranscript.bindingCodec_first_readback
#print axioms DeviceBinding.AcceptedTranscript.retainLogicalKey_exact
#print axioms DeviceBinding.AcceptedTranscript.wireTail_digest_preimage
#print axioms DeviceBinding.AcceptedTranscript.retainedSharedDeviceAuthentication
#print axioms DeviceBinding.AcceptedTranscript.wireBlocks_exact
#print axioms DeviceBinding.AcceptedTranscript.checkedTom_exact
#print axioms DeviceBinding.AcceptedTranscript.wireTransfer_exact
#print axioms DeviceBinding.AcceptedTranscript.wireRound_exact
#print axioms DeviceBinding.AcceptedTranscript.readEPH_origin
#print axioms DeviceBinding.AcceptedTranscript.retainEPH_binding
#print axioms DeviceBinding.AcceptedTranscript.retainAnnexEPH_envelope
#print axioms DeviceBinding.AcceptedTranscript.checkEPH_complete
#print axioms DeviceBinding.AcceptedTranscript.WirePorts.verifierReads
#print axioms DeviceBinding.AcceptedTranscript.WirePorts.verifierReadsCredential
#print axioms DeviceBinding.AcceptedTranscript.WirePorts.credentialScope_readback
#print axioms DeviceBinding.AcceptedTranscript.WirePorts.credentialScope_scalarWired
#print axioms DeviceBinding.AcceptedTranscript.WirePorts.producedEnvelope
#print axioms DeviceBinding.AcceptedTranscript.WirePorts.verifierReadsReframedCredential
#print axioms DeviceBinding.AcceptedTranscript.WirePorts.verifierReadsBbsInputs
#print axioms DeviceBinding.AcceptedTranscript.parsedWireSharedDeviceAuthentication
#print axioms DeviceBinding.AcceptedTranscript.parsedWireLiveCredentialAuthentication
#print axioms DeviceBinding.AcceptedTranscript.scopedWireLiveCredentialAuthentication
#print axioms DeviceBinding.AcceptedTranscript.RegisteredRequest.deviceRegistration
#print axioms DeviceBinding.AcceptedTranscript.registered11MessageDeviceWidth
#print axioms DeviceBinding.CanonicalFourSlot.liveEnrolledIssuer_extends
#print axioms DeviceBinding.CanonicalFourSlot.liveEnrolledIssuer_valid
#print axioms DeviceBinding.CanonicalFourSlot.liveEnrolledIssuer_scope
#print axioms DeviceBinding.CanonicalFourSlot.singleEnrollment_credentialReply
#print axioms DeviceBinding.CanonicalFourSlot.liveEnrolledIssuer_history
#print axioms DeviceBinding.CanonicalFourSlot.liveEnrolledIssuer_replay
#print axioms DeviceBinding.CanonicalFourSlot.liveEnrolledIssuer_public
#print axioms DeviceBinding.CanonicalFourSlot.serveEnrolled_budget
#print axioms DeviceBinding.CanonicalFourSlot.offPolicy_fresh_fullLog
#print axioms DeviceBinding.CanonicalFourSlot.policyAuthenticationBad_iff
#print axioms DeviceBinding.CanonicalFourSlot.liveIssuerNativeAuthentication
#print axioms DeviceBinding.CanonicalFourSlot.randomKeyLiveIssuerNativeAuthentication
#print axioms DeviceBinding.CanonicalFourSlot.liveIssuerSigningAdversary_budget
#print axioms DeviceBinding.CanonicalFourSlot.serving_presentationPort
#print axioms DeviceBinding.CanonicalFourSlot.randomKeyLiveSeparateDeviceAuthentication
#print axioms DeviceBinding.CanonicalFourSlot.liveSeparateDeviceSigningAdversary_budget
#print axioms DeviceBinding.CanonicalFourSlot.forwardEnrollment_run
#print axioms DeviceBinding.CanonicalFourSlot.enrolledOffPolicyForge_le
#print axioms DeviceBinding.Signing.ReplayAuxiliary.fullSchedule_resolve
#print axioms DeviceBinding.Signing.ReplayAuxiliary.fullExtract_resolve
#print axioms DeviceBinding.Signing.ReplayAuxiliary.withDevice_resolve
#print axioms DeviceBinding.Signing.ReplayAuxiliary.decorateOpen_fixed
#print axioms DeviceBinding.CanonicalFourSlot.openCredentialExtract_resolve
#print axioms DeviceBinding.CanonicalFourSlot.externalCredential_output
#print axioms DeviceBinding.CanonicalFourSlot.extractedCredential_sig
#print axioms DeviceBinding.CanonicalFourSlot.acrossNonceCandidate_forge
#print axioms DeviceBinding.CanonicalFourSlot.enrolledPrelude_projection
#print axioms DeviceBinding.CanonicalFourSlot.acrossNonceCandidate_projection
#print axioms DeviceBinding.CanonicalFourSlot.enrolledPair_attribution
#print axioms DeviceBinding.CanonicalFourSlot.livePolicyBreak_residual_or_forge
#print axioms DeviceBinding.CanonicalFourSlot.enrolledPresentationBreak_forge
#print axioms DeviceBinding.CanonicalFourSlot.forgeExp_mixture
#print axioms DeviceBinding.CanonicalFourSlot.randomDevicePresentationBreak_forge
#print axioms DeviceBinding.CanonicalFourSlot.serving_openSeparateProver
#print axioms DeviceBinding.CanonicalFourSlot.strongForgeExperiment_mixture
#print axioms DeviceBinding.CanonicalFourSlot.randomKeyLiveSeparateCredentialAuthentication
