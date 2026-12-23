import Applications
import Lean

/-!
Expose the new proofs at the original *literal types*, including the
automatically generated binder names and the private matchers of the
two query bounds. Read only the types. The kernel checks each new body.
The original theorems cannot be used as evidence in these proofs.
-/

namespace Bridges.Applications
open Lean Elab Term DeviceBinding

local elab "signatureOf " n:ident : term => do
  let c ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo n)
  unless c.levelParams.isEmpty do throwError "expected a monomorphic statement"
  return c.type

theorem ps : signatureOf DeviceBinding.PSDatePm.Config.qualifiedRecovery :=
  @PSDatePm.Config.recoveryFromSpec

theorem bbs : signatureOf DeviceBinding.BbsDatePm.Config.qualifiedRecovery :=
  @BbsDatePm.Config.recoveryFromSpec

theorem sharp : signatureOf DeviceBinding.SharpVec.WithPm.qualifiedRecovery :=
  @SharpVec.WithPm.recoveryFromSpec

end Bridges.Applications
