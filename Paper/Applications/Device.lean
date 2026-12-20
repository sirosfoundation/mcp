import DeviceBinding.CredentialDeviceReuse
import DeviceBinding.DatePmPrivateDisjoint
import DeviceBinding.FourWalletSampleResource
import DeviceBinding.FourWalletSampledRegistered
import DeviceBinding.PSFourEndpoint
import DeviceBinding.PSFourOwnLivePrivacy
import Batteries.Tactic.Alias

/-! # VIII.A and Appendix E · Additional applications

The six coordinates include the date, pseudonym input and signed device limbs.
For the device argument check the aligned verifier and extracted point, then
the full release experiment. An attempted device call can leave writes even
when a packet is suppressed. Keep the two layouts and their assumptions separate.

This entry indexes Lean evidence only. Independent ACL2 statements about the
registered verifier remain external. No wire equivalence follows for PS or BBS#.
-/

namespace Paper.Applications.Device

/-- Examine the separate disjoint layout with distinct signed positions.

E10 · Lib/DeviceBinding/DatePmSeparateBoth.lean, line 32. -/
alias layout := DeviceBinding.DatePm.Disjoint.both

/-- Check the disjoint example with different private dates.

E12 · Lib/DeviceBinding/DatePmPrivateDisjoint.lean, line 27. -/
alias differentDates := DeviceBinding.DatePm.Disjoint.privateDates

/-- Transport the native verification under the alignment premises.

E15 · Lib/DeviceBinding/CredentialDeviceReuse.lean, line 45. -/
alias nativeCheck := DeviceBinding.CredentialDevice.sameVerifier

/-- Compare native outputs on the stated matching inputs.

E16 · Lib/DeviceBinding/CredentialDeviceReuse.lean, line 53. -/
alias nativeReturn := DeviceBinding.CredentialDevice.sameExtraction

/-- Inspect sampled registration and BBS recovery with the registered checks.

E06 · Lib/DeviceBinding/FourWalletSampledRegistered.lean, line 53. -/
alias bbsRecovery := DeviceBinding.AcceptedTranscript.FourWallet.Parameters.sampledRegisteredRecovery

/-- Check the public sample conditions and failure allowances for BBS simulation.

E07 · Lib/DeviceBinding/FourWalletSampleResource.lean, line 32. -/
alias bbsResource := DeviceBinding.AcceptedTranscript.FourWallet.Parameters.sampleResource

/-- Use the retained typed PS credential packet and its original challenges.

E20 · Lib/DeviceBinding/PSFourEndpoint.lean, line 48. -/
alias psOriginal := DeviceBinding.PSFour.Setup.originalRecovery

/-- Follow the full release law and the stated device and issuer assumptions.

E22 · Lib/DeviceBinding/PSFourOwnLivePrivacy.lean, line 47. -/
alias psSimulation := DeviceBinding.PSFour.Typed.Six.liveSimulation

end Paper.Applications.Device
