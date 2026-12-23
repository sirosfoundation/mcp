import Spec.Presentation.Recovery
import Lean

/-! Consumer test with no supplied recovery proof. -/
open Lean Spec ENNReal

example {L R J : Game} {B : Binding} (i : Installation L R J B)
    {T} (q : J.Client T) (α η β : ℝ≥0∞) :
    i.RecoverAt q α η β ↔ (i.Closed q → L.Knowledge α → R.Knowledge η →
      B.Secure β → J.Returns q (α + (η + β))) := Iff.rfl

run_meta do
  let env ← getEnv
  for n in [`Proofs.recoverAt, `Bridges.Replacement.replacement,
      `Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Family.rule,
      `Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Family.substitute,
      `DeviceBinding.DatePm.qualified,`DeviceBinding.DatePm.certificate] do
    if (env.find? n).isSome then throwError "Unexpected result {n}"
  logInfo "PASS isolated recovery statement"
