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
