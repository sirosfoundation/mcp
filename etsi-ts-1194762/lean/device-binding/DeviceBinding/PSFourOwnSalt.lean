-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnRetry
import DeviceBinding.FourWalletSalt

/-! # Uniform salt control for the typed PS input

Apply the same context-free sufficient condition as FourWalletSalt.
The suffix calculation is repeated for the new device payload because
the original helper is private. No BBS registration is required. -/

namespace DeviceBinding.PSFour.Typed.Six

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open G1 G1.FourWalletRetry

private theorem zero_word (w : BindingDigest) (h : deviceSignatureRepresentative w = 0) :
    w.val = 0 ∨ w.val = p256Order := by
  rw [← ZMod.val_eq_zero, deviceSignatureRepresentative_val] at h
  have width : w.val < 2 ^ 256 := w.isLt
  unfold p256Order at h ⊢
  omega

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


theorem salt_of_small (p : Provision) (small : SmallSaltFibres p.digest) (n : PluginNonce) :
    SaltBound p n := by
  intro D T msg framed
  let q := saltPrefix (msg 0)
  have hp := common_prefix (fields {request with nonce := bytes n.val} domain D T 0) msg framed
  let fibre (v : Nat) := Finset.univ.filter fun s : DeviceSignatureSalt =>
    (p.digest (bytes (q ++ frameUint 32 s.val))).val = v
  refine (Finset.card_le_card (t := fibre 0 ∪ fibre p256Order) ?_).trans
    ((Finset.card_union_le _ _).trans ((Nat.add_le_add (small q 0 (Or.inl rfl))
      (small q p256Order (Or.inr rfl))).trans (by decide)))
  intro s hs
  have h := zero_word _ (Finset.mem_filter.mp hs).2
  rw [hp s] at h
  simpa only [fibre, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] using h

theorem consistent (p : Provision) : ∃ hash, ∀ n, SaltBound {p with digest := hash} n := by
  obtain ⟨hash,h⟩ := smallSaltFibres_consistent
  exact ⟨hash,fun n => salt_of_small {p with digest := hash} h n⟩

end DeviceBinding.PSFour.Typed.Six
