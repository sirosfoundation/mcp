-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CredentialDeviceCompatibility
import DeviceBinding.FourWalletIssuance
import DeviceBinding.G9DeviceRequest
import DeviceBinding.FourWalletContext

/-! # The registered device selection on the six-message vector

The PS test can use exactly this ordered list of committed positions.
The four-entry request codec is a typed device component here.
In particular its origin does not give a new parser for a PS credential. -/

namespace DeviceBinding.CredentialDevice
open Socket CanonicalFourSlot AcceptedTranscript AcceptedTranscript.FourWallet
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable (p : Parameters) (n : Nonce)
local notation "Base" => Parameters.base p policy.readDisclosed n
local notation "C" => G9.deviceCodec Base
local notation "pos" => (id : Fin 6 → Fin 6)

theorem slotsSix :
    deviceWire C = [2,3,4,5] ∧
    ((deviceWire C).filterMap fun j => (List.ofFn pos)[j]?) =
      ([2,3,4,5] : List (Fin 6)) ∧
    (List.ofFn ((C).request.corePosition)).Nodup := by
  rw [projected]
  change List.ofFn (fun j : Fin 4 => j.succ.succ.val) = [2,3,4,5] ∧
    List.ofFn limb = [2,3,4,5] ∧ (List.ofFn limb).Nodup
  decide

theorem issuedSix (M : Fin 6 → RawIssuerMessage) (h : policy.admits M) :
    IsDeviceEncoding cfg.bx (limbsOf (cfg := cfg) C pos (policy.encode ∘ M)) :=
  deviceChecks Base rfl (fun _ => rfl) rfl M h

theorem seedSix (M : Fin 6 → RawIssuerMessage) (h : policy.admits M) (i : Fin 1) :
    policy.encode (M (pos (p.pm.positions i))) ≠ 0 :=
  by
    change policy.encode (M 1) ≠ 0
    intro eq
    have H : 0 < (policy.encode (M 1)).val := h.2.2.1
    rw [eq,ZMod.val_zero] at H
    exact (lt_irrefl _) H

variable (d : {s : P256Scalar // s ≠ 0})
private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

theorem actualSix :
    policy.admits (rawMessages d) ∧
    policy.encode ∘ rawMessages d = messages d ∧
    (messages d date.position).val = 37200 ∧
    (messages d (p.pm.positions 0)) = 1 ∧
    IsDeviceEncoding cfg.bx (limbsOf (cfg := cfg) C pos (messages d)) ∧
    p256CanonicalCoordinates (d.val • p256Generator) =
      some (keyXY cfg.bx (limbsOf (cfg := cfg) C pos (messages d))) :=
  ⟨raw_admitted d,raw_encode d,messages_date d,messages_seed d,messages_canonical d⟩

end DeviceBinding.CredentialDevice
