import Socket.Credential.MatrixCore
import Batteries.Tactic.Alias

/-! # VII · Replace the credential provider

There are two routes. For adversarial submissions use the new authentication
argument with a qualifying family. For honest bounds match each new true input
to an eligible old input at the same request, under the displayed coverage law.
The old key and witness may be different. The implication is one way.

In the combined theorem, inspect the terms for changing real predicate views
and public sampler outputs. They need not vanish. Signing calls are bounded
separately from the probability of a successful issuer forgery.
-/

namespace Paper.Reuse.Core

/-- Attach the new credential knowledge guarantee to the retained family.

I202 · Lib/Socket/Credential/MatrixTarget.lean, line 51. -/
alias familyArgument := Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Family.replaceKnowledge

/-- Use the new issuer and its own eligible prefix and reader.

I207 · Lib/Socket/Credential/MatrixFamilyRecovery.lean, line 57. -/
alias oneIssuance := Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Family.substituteIssued

/-- Transfer an honest failure bound under the stated coverage and new credential conditions.

I147 · Lib/Socket/Credential/TypedCompletenessTransfer.lean, line 118. -/
alias retainedChecks := Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared.Reliability.byCoverage

/-- Transport the old privacy guarantee when the retained inputs have the required
counterpart.

I023 · Lib/Socket/Credential/TypedPrivacyReuse.lean, line 73. -/
alias coveredPrivacy := Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared.Transfer.byCoverage

/-- Inspect the combined theorem with distinct honest and adversarial hypotheses. Its two
closure premises apply to different clients.

I233 · Lib/Socket/Credential/MatrixCore.lean, line 24. -/
alias fourGuarantees := Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.reuseFamily

end Paper.Reuse.Core
