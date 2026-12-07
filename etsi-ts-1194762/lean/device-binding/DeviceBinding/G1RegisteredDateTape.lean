-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1RegisteredStages
import DeviceBinding.G2BbsWideSampler

/-! # Exact wallet law for the independent DATE tape -/

namespace DeviceBinding.AcceptedTranscript.G1

open G2 Socket OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxRecDepth 8000

variable {L N U k : Nat} {Tom : Type} {cfg : TransferConfig}
variable [AddCommGroup Tom] [Module TomScalar Tom]

private theorem fixedDateWallet_eq (h : FourEntryHolderConfig L N U k Tom cfg)
    (tape : DateScalarTape h.dateCfg) :
    fourEntryHolderWideBbs { h with dateTape := tape } =
      fourStages h.bbsWideStage
        (fun _ => dateFromTape h.dateCfg h.request.pedersen h.dateStatement h.dateCyclic h.dateOpening tape)
        (fun _ _ => h.pseudonymStage) (fun _ _ _ => h.deviceStage) := rfl

/-- The registered real run selects its DATE tape independently of the
    original wide-BBS wallet. Both distributions include all four proof fields,
    every abort and the resulting mixed oracle cache for any starting table. -/
theorem registeredReal_eq_fixedDateMixture (h : FourEntryHolderConfig L N U k Tom cfg)
    (cache : h.Cache) :
    (registeredReal h).run cache =ᵈ
      (registeredDateWideTape h.dateCfg >>= fun tape =>
        (fourEntryHolderWideBbs { h with dateTape := tape }).run cache) := by
  rw [registeredReal_eq_fourStages h]
  refine (fourStages_dateFromSampler_eq h.dateCfg h.request.pedersen h.dateStatement h.dateCyclic
    h.bbsWideStage (fun _ _ => h.pseudonymStage) (fun _ _ _ => h.deviceStage)
    h.dateOpening (registeredDateWideTape h.dateCfg) cache).trans ?_
  exact EvalDistEq.bind_right (registeredDateWideTape h.dateCfg) fun tape => by
    rw [fixedDateWallet_eq h tape]

end DeviceBinding.AcceptedTranscript.G1
