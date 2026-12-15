-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnRetry
import DeviceBinding.PSFourTypedDelivery

/-! # A live device run on the typed six-coordinate input

The result retains the returned view, original K, selected transfer
and final cache. No fresh oracle reply is attached after success. -/

namespace DeviceBinding.PSFour.Typed.Six

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

open G1 G2 FourWalletRetry SharedBitFSPrivacy SharedBitWirePrivacy OracleComp OracleSpec ENNReal
variable (p : Provision) (d : {s : P256Scalar // s ≠ 0})
    (n : PluginNonce) (r : Fin 6 → BLSScalar)
local notation "pts" => PS.commitments p.pg id (messages d) r
local notation "C" => localDevice (cfg := cfg) request domain pts p.pg 128 32 p.digest n
local notation "W" => deviceWitness (cfg := cfg) request domain p.pg 128 32 p.digest n (messages d) r d

local notation "width" => count (cfg := cfg) request domain pts p.pg 128 32 p.digest n

def Sent (z : Output BlsG1 TomPoint Key cfg (C).stmt.commitments.length
    (MixedChallenge .sharedBit (C).stmt.commitments.length cfg.reps cfg.bc)) : Prop :=
  ∃ U salt K tr body xs, z.view = (U, some (salt,K,tr,body)) ∧ tr.selected = some xs ∧
    Delivered (cfg := cfg) request domain pts p.pg p.digest n
      (widen (cfg := cfg) width z.cache) K ((C).message U salt)

theorem sent_iff (cache : Cache Key (MixedChallenge .sharedBit (C).stmt.commitments.length cfg.reps cfg.bc)) {z : Output BlsG1 TomPoint Key cfg (C).stmt.commitments.length
    (MixedChallenge .sharedBit (C).stmt.commitments.length cfg.reps cfg.bc)} (hz : z ∈ support (realMixed registeredDevicePointEncoding C W cache)) :
    Sent p d n r z ↔ ¬ SharedBitFSPrivacy.aborts z.view := by
  constructor
  · rintro ⟨U,salt,K,tr,body,xs,h,hx,_⟩
    rw [h]
    change tr.selected ≠ none
    rw [hx]; exact Option.some_ne_none _
  · intro pass
    obtain ⟨U,salt,K,tr,body,xs,h,hx⟩ := view_eq_of_not_aborts pass
    exact ⟨U,salt,K,tr,body,xs,h,hx,delivered (cfg := cfg) request domain pts salt p.pg 128 32 p.digest n
      fits W (admitsDevice p d n r) cache (Or.inr (Or.inr rfl)) validTransfer rfl hz h hx⟩

theorem no_release (cache : Cache Key (MixedChallenge .sharedBit (C).stmt.commitments.length cfg.reps cfg.bc)) (salt : SaltBound p n) :
    Pr{let z ← realMixed registeredDevicePointEncoding C W cache}[¬ Sent p d n r z] ≤ 3 * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  apply le_trans _ (device_abort_le p d n r salt cache)
  apply le_of_eq
  apply prEvent_congr_of_support
  intro z hz
  simp only [sent_iff p d n r cache hz,not_not]

end DeviceBinding.PSFour.Typed.Six
