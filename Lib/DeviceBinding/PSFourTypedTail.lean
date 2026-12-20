-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourTypedRegistration

/-! # Exact readback of announcements in the PS-specific test -/

namespace DeviceBinding.PSFour.Typed

open Socket AcceptedTranscript AcceptedTranscript.G2 CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {N limbs reps : ℕ} (req : FixedDeviceRequest limbs N) (context : Octets)
    (points : Fin N → BlsG1) (T : Fin limbs → TomPoint) (salt : DeviceSignatureSalt)

variable (n : PluginNonce) {raw : ByteArray}
    (a : DeviceAnnouncements BlsG1 TomPoint limbs reps)
    (r : DeviceResponses limbs reps)
local notation "R" => installed (reps := reps) req context

def first (nz : a.noncePoint ≠ 0) : (R).First :=
  ⟨(frameDeviceProof salt a r).wire.tail,a.bindingTail,
    tail req context salt a r nz⟩

theorem read_first (nz : a.noncePoint ≠ 0) :
    DeviceCanonicalCodecs.First.decoded R (first req context salt a r nz) = a.bindingTail :=
  Option.some.inj (((R).first_decodes _).symm.trans (tail req context salt a r nz))

theorem restored (nz : a.noncePoint ≠ 0)
    (h : frameAt req context points a.tom salt n = some raw) :
    (R).nativeFirst (statement req context points a.tom salt n h)
      (first req context salt a r nz) = a := by
  rw [DeviceCanonicalCodecs.nativeFirst,read_first,
    (actual req context points a.tom salt n (reps := reps) h).1]
  exact bindingTail_withTom a

theorem statement_read (h : frameAt req context points T salt n = some raw) (bx : ℕ) :
    ((R).nativeStatement (statement req context points T salt n h) bx).val =
      ⟨bx,List.ofFn (points ∘ req.corePosition),raw⟩ := by
  change PublicStatement.mk bx (List.ofFn ((DeviceCanonicalCodecs.Stmt.decoded R
    (statement req context points T salt n h)).coreCommitments ∘ req.corePosition)) raw = _
  rw [(actual req context points T salt n (reps := reps) h).1]
  rfl

theorem address (nz : a.noncePoint ≠ 0)
    (h : frameAt req context points a.tom salt n = some raw) :
    (R).mixedHashIn (statement req context points a.tom salt n h)
      (first req context salt a r nz) = .inr (raw,(frameDeviceProof salt a r).wire.tail) := rfl

end DeviceBinding.PSFour.Typed
