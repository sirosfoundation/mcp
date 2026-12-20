import Socket.Credential.HiddenFlag
import Socket.Credential.SelectionLimit
import Socket.Credential.TransferBit
import Batteries.Tactic.Alias

/-! # VII.D · Boundaries of reuse

These are finite examples or conditional statements about experiments. Each one
changes a specific hypothesis. They are separate from the DATE verifier and do
not exhibit a failure of a sound DATE proof.
-/

namespace Paper.Reuse.Limits

/-- Exact whole-view simulation can coexist with a local obstruction when local openings are
fixed individually.

I024 · Lib/Socket/Credential/OpeningBit.lean, line 132. -/
alias localAndJoint := Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.OpeningBit.separation

/-- A new true input outside old coverage can invalidate the reuse implication.

I025 · Lib/Socket/Credential/HiddenFlag.lean, line 190. -/
alias uncovered := Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.HiddenFlag.counterexample

/-- A defective checker can be masked by a restrictive authentication relation. Honest
agreement cannot certify it on malicious packets.

I151 · Lib/Socket/Credential/TransferBit.lean, line 247. -/
alias honestAndAdversarial := Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.TransferBit.separation

/-- Distinguish a fixed-input guarantee from a choice made after observing setup.

I150 · Lib/Socket/Credential/SelectionLimit.lean, line 43. -/
alias adaptiveChoice := Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.SelectionTest.gap

end Paper.Reuse.Limits
