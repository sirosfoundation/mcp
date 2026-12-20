import Socket.Credential.FamilySelection
import Socket.Credential.MatrixAdd
import Batteries.Tactic.Alias

/-! # VII · Change an installed family

All three changes use existing commitment positions. Count each added occurrence.
For replacement and removal the coverage premise concerns the honest input domain.
Adversarial guarantees require a usable certificate for the retained family.
A joint guarantee on a larger conjunction does not automatically restrict to it.

For multiple changes, a batch can be assembled before the comparison with the
credential. The final binding client must be eligible. Equality of occurrence sums
under reindexing does not justify reordering calls on a live oracle table.
-/

namespace Paper.Reuse.Predicates

/-- Reuse the honest bounds and apply the retained security argument together with the extra
predicate.

I215 · Lib/Socket/Credential/MatrixAdd.lean, line 21. -/
alias add := Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment.addOne

/-- Match the new true inputs to covered old ones, then check the new predicate and both
projected clients.

I237 · Lib/Socket/Credential/MatrixChange.lean, line 23. -/
alias replace := Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment.replaceOne

/-- Project the old honest views on covered inputs and require the retained adversarial
guarantee directly.

I238 · Lib/Socket/Credential/MatrixChange.lean, line 51. -/
alias remove := Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment.removeOne

/-- Qualify the extended family before comparing it with the core.

I210 · Lib/Socket/Credential/FamilyExtend.lean, line 82. -/
alias extendFamily := Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment.Batch.extend

/-- Apply one binding allowance to a qualifying final comparison.

I211 · Lib/Socket/Credential/FamilyAttachOnce.lean, line 27. -/
alias attachOnce := Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment.Batch.attachOnce

/-- An occurrence-preserving bijection preserves the stated sum of local costs.

I232 · Lib/Socket/Credential/FamilySelection.lean, line 66. -/
alias sameSum := Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Selection.sameCost

end Paper.Reuse.Predicates
