import Socket.Credential.MatrixFamilyUnion
import Batteries.Tactic.Alias

/-! # IV · The boundary between a credential and its predicates

A request declares ordered projections of committed positions. The credential
reader accounts for one authenticated vector. A predicate reader supplies a witness
and openings for its projection. The installer aligns both views of the commitments.

Start at the equality below. It concerns a family game with its admissibility rule
held fixed. Admission of the projected prover for a specific installation is a
separate obligation. In particular, changing the core need not preserve its cost.
-/

namespace Paper.Contracts

/-- Replace the authentication component while keeping the open family game and admissibility
rule.

I192 · Lib/Socket/Credential/MatrixFamilyGame.lean, line 36. -/
alias sameFamilyGame := Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Family.sameKnowledge

/-- Combine the individual reader guarantees into a family guarantee. A direct joint
certificate is also usable where a family guarantee is a premise.

I197 · Lib/Socket/Credential/MatrixFamilyUnion.lean, line 91. -/
alias fromMembers := Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Family.certify

end Paper.Contracts
