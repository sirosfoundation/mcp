import DeviceBinding.BbsAfterExtra
import DeviceBinding.PSShowFixed
import DeviceBinding.SharpMergeAllowance
import DeviceBinding.SharpMergeSix
import Batteries.Tactic.Alias

/-! # VIII.C–D · Earlier honest presentations

The challenge game separates the claimant's successful signing calls from the
honest enrollment. Inspect the observer interface, notification and final nonce,
then the retained original distribution. An honest-only row does not confer
entitlement. A fresh unsupported acceptance is covered by the corresponding
miss bound. The cost expressions and the derived clients depend on the core.
The oracle table is part of the analysis. It is not given wholesale to an
observer whose interface only exposes calls and replies.
-/

namespace Paper.Applications.Attribution

/-- Use the PS comparison after bounded honest presentations.

I381 · Lib/DeviceBinding/PSShowClaims.lean, line 83. -/
alias ps := DeviceBinding.HonestShows.afterShows

/-- Check the numerical specialization and its hypotheses.

I391 · Lib/DeviceBinding/PSShowFixed.lean, line 77. -/
alias psSpecialization := DeviceBinding.HonestShows.afterShows256

/-- Inspect the BBS comparison with its extra sample, prior-contact costs and issuer
alternatives.

I394 · Lib/DeviceBinding/BbsAfterExtra.lean, line 82. -/
alias bbs := DeviceBinding.BbsShows.afterShowsExtra

/-- Use the one-pass keyed comparison, charging the corresponding provider client for holder
and vector together.

I588 · Lib/DeviceBinding/SharpMergeBound.lean, line 56. -/
alias keyed := DeviceBinding.SharpVec.WithPm.OnePass.afterShows

/-- Read the accounting identity for this client. It cannot replace a different provider
advantage for free.

I578 · Lib/DeviceBinding/SharpMergeAllowance.lean, line 46. -/
alias keyedCost := DeviceBinding.SharpVec.WithPm.OnePass.bound_eq

/-- Apply the keyed comparison to the six-message profile with its concrete alignment and
call bounds.

I625 · Lib/DeviceBinding/SharpMergeSix.lean, line 36. -/
alias keyedSix := DeviceBinding.DateComparison.Six.Sharp.afterFamilyShowsOnePass

end Paper.Applications.Attribution
