-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePmIssuerPrivacy

/-! # Two PS credentials issued on a single choice of visible inputs

The phase-one PS signature, including the private fresh draw, is
generated in each experiment. Its distribution is not an input. -/

namespace DeviceBinding.PSDatePm.Config
open PSDate (Holder)
open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {L N D k : ℕ} {Msg GT Nonce : Type} (C : Config L N D k Msg)
    [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))
    (M : Fin L → Msg) (pack : Nonce → PluginNonce)
    (digest : BindingDigest)


open AcceptedTranscript.G2
open PSDate.Config (fresh_step)
variable [DecidableEq (Address GT L N D)] [SampleableType Nonce]

variable (V : Fin L → Msg)
    (ok : C.Ready M) (rv : C.Ready V)
    (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (shown : M ∘ C.rev = V ∘ C.rev)
    (nym : C.polynomial (C.encode ∘ M) = C.polynomial (C.encode ∘ V))

include ok rv gen shown nym

theorem issued_compare :
    C.playIssued e base cyclic M pack digest C.tapes =ᵈ
      C.playIssued e base cyclic V pack digest C.tapes := by
  have a := C.issued_privacy e base cyclic M pack digest ok gen
  rw [shown,nym] at a
  exact a.trans (C.issued_privacy e base cyclic V pack digest rv gen).symm

theorem issued_compare_direct :
    C.playIssued e base cyclic M pack digest (C.directTapes ok.count) =ᵈ
      C.playIssued e base cyclic V pack digest (C.directTapes rv.count) := by
  have a := C.direct_issued_privacy e base cyclic M pack digest ok gen
  rw [shown,nym] at a
  exact a.trans (C.direct_issued_privacy e base cyclic V pack digest rv gen).symm

end DeviceBinding.PSDatePm.Config
