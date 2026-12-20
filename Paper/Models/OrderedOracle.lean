import Socket.Credential.FamilyObservation
import Socket.Credential.OrderedRetryLaw
import Batteries.Tactic.Alias

/-! # VI.B · Execution on a shared table

Read the execution contract first. The compared programs must agree on what each
call can observe, in the specified order. A failure can preserve earlier writes.
A bound established for one conditional input cannot be used at every reachable
state without checking the corresponding hypothesis.
-/

namespace Paper.Models.OrderedOracle

/-- Apply an honest block guarantee to its observable report.

I195 · Lib/Socket/Credential/FamilyObservation.lean, line 60. -/
alias honest := Socket.Credential.Ordered.honest_report

/-- Account for the observable report in the ordered privacy comparison.

I220 · Lib/Socket/Credential/FamilyObservation.lean, line 33. -/
alias privateView := Socket.Credential.Ordered.private_report

/-- The small probe is a model of state retention on refusal. It gives no deployed retry
probability.

I028 · Lib/Socket/Credential/OrderedRetryLaw.lean, line 63. -/
alias retry := Socket.Credential.OrderedProbe.after_refusal

end Paper.Models.OrderedOracle
