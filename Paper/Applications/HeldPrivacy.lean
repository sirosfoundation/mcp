import DeviceBinding.DateHeldFinite
import DeviceBinding.TripleHeldFinite
import Batteries.Tactic.Alias

/-! # VIII.B · Transfer to a held PS credential

Fix the installation and the visible input, including a pseudonym when present.
There is one initial issuance. Requests may depend on earlier observations and
the real table persists. For each fresh preparation, the relevant cover is
chosen before that draw. Read the bound as an expectation in the actual session.

The proof uses an auxiliary BBS comparison. Its issuer-linked pair is not an
input to the public PS simulator. The two dependency checks distinguish the
transfer route from direct PS privacy. Their conclusions concern logical reads.
-/

namespace Paper.Applications.HeldPrivacy

/-- Start with the DATE comparison at the specified inputs.

I050 · Lib/DeviceBinding/DatePrivacyTransfer.lean, line 61. -/
alias dateStep := DeviceBinding.DateComparison.Six.Transfer.fromBbs

/-- Compare the DATE and pseudonym configuration at its specified inputs.

I060 · Lib/DeviceBinding/TripleSwapTransfer.lean, line 65. -/
alias twoSteps := DeviceBinding.TripleProfile.Swap.fromBbs

/-- Allow a finite occupied initial cache, repeated nonces and adaptive reads for DATE.

I278 · Lib/DeviceBinding/DateHeldFinite.lean, line 94. -/
alias dateHistory := DeviceBinding.DateComparison.Six.Transfer.Held.finite_history

/-- Retain the public pseudonym, visible failures and actual persistent state for the
overlapping configuration.

I286 · Lib/DeviceBinding/TripleHeldFinite.lean, line 85. -/
alias bothHistory := DeviceBinding.TripleProfile.Swap.Held.finite_history

end Paper.Applications.HeldPrivacy
