import Socket.Credential.FamilyAssembly
import Socket.Credential.MatrixConditional
import Batteries.Tactic.Alias

/-! # V · Assemble the guarantees

Start with the model and the selected occurrences. Fix the permissible projected
programs before applying their guarantees. The honest and adversarial conclusions
use different premises. In the displayed selection theorem, the core and every
selected occurrence supply their laws. Hiding concerns public parameters too.

The issuance conclusion compares the actual audit and play laws. Inspect the
separate issuer advantage and the inherited signing cap in the last conjunct.
-/

namespace Paper.Composition

/-- Collect the four conclusions for a selected list with perfect local completeness. Count
every occurrence in both sums, including repeated selections.

I209 · Lib/Socket/Credential/FamilyAssembly.lean, line 35. -/
alias selectedMembers := Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Selection.assemble

/-- Use the independent setup construction with bounded local honest failures. This theorem
concerns the proof system. The issuer game is separate.

I129 · Lib/Socket/Credential/CompositeKnowledge.lean, line 88. -/
alias boundedFailure := Socket.Credential.Disclosure.Abstract.Selected.Side.Composite.composeWithFailures

/-- At the same accepted input, assemble the local returns or exhibit conflicting messages at
one commitment.

I134 · Lib/Socket/Credential/AbstractAssembly.lean, line 121. -/
alias sameOpening := Socket.Credential.Disclosure.Abstract.recover_or_binding

/-- Apply ordinary local reader bounds to an eligible public prefix. The early wallet can
react to signing replies but ignores the proof setup.

I005 · Lib/Socket/Credential/TypedPublicComposition.lean, line 93. -/
alias earlyIssuance := Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Issue.PrefixView.ordinary

/-- Extend the earlier view by one fresh predicate using the opening projections and the
public simulator specified in the theorem.

I016 · Lib/Socket/Credential/IncrementPrivacy.lean, line 60. -/
alias addPrivacy := Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment.privacy

/-- Bound additional failure on earlier successes, retaining the probability of the old
failures.

I214 · Lib/Socket/Credential/MatrixConditional.lean, line 88. -/
alias addFailure := Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment.conditional

end Paper.Composition
