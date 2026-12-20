-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourTypedRegistration

/-! # The honest native device input in the independent PS context

This isolates the framing limits from all private draws. Ordered
selection uses the fixed request. Neither the device witness nor the
signing routine needs to interpret a credential signature. -/

namespace DeviceBinding.PSFour.Typed

open Socket AcceptedTranscript AcceptedTranscript.G2 CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {N limbs reps : ℕ} (req : FixedDeviceRequest limbs N) (context : Octets)
    (points : Fin N → BlsG1) (T : Fin limbs → TomPoint) (salt : DeviceSignatureSalt)

open SharedBitLocalPrivacy SharedBitFSPrivacy SharedBitWirePrivacy
variable {cfg : TransferConfig} (pg : PedGens BlsG1) (cap sets : ℕ)
    (hash : ByteArray → BindingDigest) (n : PluginNonce)

structure Fits : Prop where
  index : req.pluginIndex < 256 ^ 2
  size : 116 + (octets "ecdsa-pop/1".toUTF8).length + (octets req.attributeName).length +
    (octets req.params).length + ((header context).length + N * 48) + limbs * 33 < 256 ^ 4

theorem point_length : (frameBlsCorePointWords points).length = N * 48 := by
  change ((List.ofFn points).flatMap (fun p => octets (encodeBlsG1Point p.val))).length = _
  rw [flatMap_fixedLength (fun p : BlsG1 => octets (encodeBlsG1Point p.val))
    (fun p => encodeBlsG1Point_length p.val),List.length_ofFn]

theorem framed (fit : Fits req context) :
    ∃ b, frameAt req context points T salt n = some b ∧ 0 < b.size := by
  unfold frameAt
  refine frameDeviceMessage_of_lengths _ fit.index ?_ ?_ ?_
  · simpa only [fields,envelope,List.length_append,point_length,frameTomPointWords_length]
      using fit.size
  · have := n.property
    simp [fields,octets,bytes]
    omega
  · simp [fields,frameUint_length]

private def blank (m : ℕ) (cfg : TransferConfig) : ChallengeWords .sharedBit m cfg.reps cfg.bc :=
  ⟨fun _ _ => ⟨0,Nat.pow_pos (by decide)⟩,0,0,fun _ => false,()⟩

def localDevice : Context BlsG1 TomPoint cfg :=
  let v := List.ofFn (points ∘ req.corePosition)
  let h : v.length = limbs := List.length_ofFn
  { Y0 := pg.Y0, Y1 := pg.Y1, GT := tomGT, HT := tomHT
    stmt := ⟨cfg.bx,v,ByteArray.empty⟩, cap := cap, sets := sets
    message := fun U s =>
      (frameAt req context points (U ∘ Fin.cast h.symm) s n).getD ByteArray.empty
    digest := hash
    tape := fun _ _ _ _ => blank v.length cfg
    fallback := blank v.length cfg }

local notation "C" => localDevice (cfg := cfg) req context points pg cap sets hash n

theorem count : (C).stmt.commitments.length = limbs := List.length_ofFn

theorem message (fit : Fits req context) (U : Fin (C).stmt.commitments.length → TomPoint) :
    frameAt req context points (U ∘ Fin.cast (count req context points pg cap sets hash n
      (cfg := cfg)).symm) salt n = some ((C).message U salt) := by
  obtain ⟨b,hb,_⟩ := framed req context points
    (U ∘ Fin.cast (count req context points pg cap sets hash n (cfg := cfg)).symm) salt n fit
  change _ = some ((frameAt req context points (U ∘ Fin.cast (count req context points pg cap sets hash n (cfg := cfg)).symm) salt n).getD ByteArray.empty)
  rw [hb]
  rfl

end DeviceBinding.PSFour.Typed
