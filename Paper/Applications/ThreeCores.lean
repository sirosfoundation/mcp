import DeviceBinding.BbsFamilyRecovery
import DeviceBinding.PSFamilyRecovery
import DeviceBinding.SharpPmRecovery
import DeviceBinding.ThreeLive
import Batteries.Tactic.Alias

/-! # VIII.B and VIII.D · Reuse the native readers

Begin with the DATE and polynomial pseudonym statements. Inspect the compatibility
hypotheses for evidence about the original packet. Each application obtains that
evidence in its own game and supplies authentication, signed coordinates and
issuer conditions. Reusing the reader implication does not identify the three
query distributions. Use the dependency check to see which proof is used.
-/

namespace Paper.Applications.ThreeCores

/-- The native predicate result is independent of the authentication reduction.

I241 · Lib/DeviceBinding/DatePmFamily.lean, line 47. -/
alias readers := DeviceBinding.DatePm.qualified

/-- Apply the family to BBS with its own issuer alternatives and admissibility conditions.

I245 · Lib/DeviceBinding/BbsFamilyRecovery.lean, line 71. -/
alias bbs := DeviceBinding.BbsDatePm.Config.qualifiedRecovery

/-- Use PS authentication and its own replay in the public-key experiment.

I246 · Lib/DeviceBinding/PSFamilyRecovery.lean, line 66. -/
alias ps := DeviceBinding.PSDatePm.Config.qualifiedRecovery

/-- Use the typed BBS# extension with distinct validity and holder challenges and keyed
verification.

I255 · Lib/DeviceBinding/SharpPmRecovery.lean, line 66. -/
alias keyed := DeviceBinding.SharpVec.WithPm.qualifiedRecovery

/-- Check the shared vector in the aligned three-core case.

I250 · Lib/DeviceBinding/ThreeLive.lean, line 40. -/
alias sharedVector := DeviceBinding.DatePm.Three.shared_vector

/-- Inspect the overlap regression separately from the disjoint arrangement.

I248 · Lib/DeviceBinding/ThreeLayouts.lean, line 47. -/
alias overlap := DeviceBinding.DatePm.Three.overlap

end Paper.Applications.ThreeCores
