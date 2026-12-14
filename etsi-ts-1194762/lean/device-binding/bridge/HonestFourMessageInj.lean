-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.FourWalletRetry

/-! # A digest-only sufficient condition for the shared-bit signer bound -/

namespace DeviceBinding.AcceptedTranscript.G2.LiveSalt

open G9 CanonicalFourSlot G2 Socket

set_option exponentiation.threshold 1024

-- The final field label is the length byte 2 followed by ASCII “nh”.
private theorem suffix (a b : Octets) (f : Octets → Octets) (s t : DeviceSignatureSalt)
    (same : a = b) (field : ∀ w, f w = [2, 110, 104] ++ (frameUint 4 w.length ++ w)) :
    bytes (a ++ f (frameUint 32 s.val)) =
    bytes ((octets (bytes (b ++ f (frameUint 32 t.val)))).take
      ((octets (bytes (b ++ f (frameUint 32 t.val)))).length - 32) ++ frameUint 32 s.val) := by
  rw [same, field, field]
  simp only [frameUint_length, ← List.append_assoc, octets, bytes, List.toList_toArray]
  rw [List.length_append, frameUint_length, Nat.add_sub_cancel, List.take_left]

private theorem get_frame {p : Prop} [Decidable p] {x y : ByteArray}
    (h : (if p then some x else none) = some y) : y = x := by
  split at h
  · exact (Option.some.inj h).symm
  · contradiction

/-- The portion before the final 32 salt bytes, including the nh label and length. -/
def saltPrefix (m : ByteArray) : Octets :=
  (octets m).take ((octets m).length - 32)

/-- The final nh field has a fixed label and length word. Cutting the
last 32 bytes off any one frame recovers the prefix common to all salts. -/
private theorem common_prefix (m : MessageFields) (msg : DeviceSignatureSalt → ByteArray)
    (ok : ∀ s, frameDeviceMessage {m with nh := frameUint 32 s.val} = some (msg s)) :
    ∀ s, msg s = bytes (saltPrefix (msg 0) ++ frameUint 32 s.val) := by
  unfold frameDeviceMessage at ok
  have framed (u : DeviceSignatureSalt) := get_frame (ok u)
  have tail (s t : DeviceSignatureSalt) :
      msg s = bytes ((octets (msg t)).take ((octets (msg t)).length - 32) ++ frameUint 32 s.val) := by
    rw [framed s, framed t]
    refine suffix _ _ _ s t ?_ ?_
    · apply congrArg₂ (· ++ ·)
      · apply congrArg₂ (· ++ ·)
        · rfl
        · apply congrArg
          apply congrArg₂ (· ++ ·) <;> rfl
      · rfl
    · intro w
      rfl
  exact fun s => tail s 0


theorem unique {limbs N L k : Nat} {base : BbsEphRequest limbs N L}
    {date : DateRangePortConfig N} {pm : PolynomialPseudonymPortConfig N k}
    (ctx : RegisteredFrameContext base date pm) (D : Fin N → BlsG1) (T : Fin limbs → TomPoint)
    (msg : DeviceSignatureSalt → ByteArray)
    (framed : ∀ s, frameDeviceMessage (ctx.deviceMessageFields D T s) = some (msg s)) :
    Function.Injective msg := by
  have common := common_prefix (ctx.deviceMessageFields D T 0) msg framed
  intro s t e
  rw [common s,common t] at e
  have word := congrArg octets e
  simp only [octets,bytes,List.toList_toArray] at word
  have equal := congrArg unsigned (List.append_cancel_left word)
  have size (i : DeviceSignatureSalt) : i.val < 256^32 := i.isLt
  rw [unsigned_frameUint _ _ (size s),unsigned_frameUint _ _ (size t)] at equal
  exact Fin.ext equal

end DeviceBinding.AcceptedTranscript.G2.LiveSalt
