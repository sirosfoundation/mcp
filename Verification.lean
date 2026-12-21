import Paper
import DeviceBinding.BbsMixExample
import DeviceBinding.BbsMixPublic
import DeviceBinding.PSMultiFixedNonce
import DeviceBinding.PSMultiRecording
import DeviceBinding.PSMultiUnfiltered
import DeviceBinding.SharpMixEligible
import DeviceBinding.SharpMixInstall
import Socket.Credential.MultiExercise
import Attribution.BbsScore
import Attribution.KeyedSixSampled
import Verify.Example

/-! The default build includes the paper, interleaved applications, sampled
issuers and keyed verification. `Verify.Example` imports the multi-credential
holder schedule through `Verify.Six`. The paper imports stay independent. -/
