import Socket.Credential.FamilySelected
import Batteries.Tactic.Alias

/-! # VI.A · Independent proof parameters

The installation must implement the stated joint and projected trials. Inspect each
marginal law before using the family theorem. Program eligibility includes the
structured tape used by a projected prover. A credential secret or an otherwise
unavailable setup seed cannot simply be added to the reader input.
-/

namespace Paper.Models.Independent

/-- Identify the credential projection of the joint trial.

I217 · Lib/Socket/Credential/MatrixFamilyRule.lean, line 58. -/
alias credentialProjection := Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Family.leftLaw

/-- Identify the family projection on the same original submission.

I218 · Lib/Socket/Credential/MatrixFamilyRule.lean, line 66. -/
alias predicateProjection := Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Family.rightLaw

/-- Require separate closure for the presentation and issuance projections when installing
the chosen family.

I208 · Lib/Socket/Credential/FamilySelected.lean, line 33. -/
alias selected := Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Selection.attach

end Paper.Models.Independent
