import Socket.Credential.HeldReport
import Socket.Credential.OrderedLedger
import Batteries.Tactic.Alias

/-! # VI.D · Repeated observations

A fixed initial draw persists across a history. Determine which conditional inputs
can occur, then price the per-request errors with the history law specified in
the theorem. A charge chosen after the next fresh tape would need another argument.
-/

namespace Paper.Models.Adaptive

/-- Retain the public draw and the sequence of observations in the ordered ledger.

I033 · Lib/Socket/Credential/OrderedLedger.lean, line 84. -/
alias reports := Socket.Credential.Ordered.Repeated.public_ledger

/-- Pass from the conditional held-input statements to the history comparison.

I264 · Lib/Socket/Credential/HeldReport.lean, line 79. -/
alias held := Socket.Credential.Session.Held.history

/-- Read the accumulated charge in expectation for the delivery experiment.

I263 · Lib/Socket/Credential/HeldReport.lean, line 36. -/
alias accounting := Socket.Credential.Session.Held.ledger_mean

end Paper.Models.Adaptive
