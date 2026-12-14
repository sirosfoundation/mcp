-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.FourWalletRetry

/-! # A digest-only sufficient condition for the shared-bit signer bound -/

namespace DeviceBinding.AcceptedTranscript.G1.FourWalletRetry

open G9 CanonicalFourSlot G2 Socket

set_option exponentiation.threshold 1024

/-- At each fixed byte prefix, neither of the two digest words reducing
to zero has more than one quarter of the possible 32-byte suffixes. -/
def SmallSaltFibres (digest : ByteArray → BindingDigest) : Prop :=
  ∀ (p : Octets) (v : Nat), v = 0 ∨ v = p256Order →
    (Finset.univ.filter fun s : DeviceSignatureSalt =>
      (digest (bytes (p ++ frameUint 32 s.val))).val = v).card ≤ 2 ^ 254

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

/-- A finite family of prefixes at one fixed registration and nonce. Use
salt zero to read off the prefix for each vector of six nonidentity BLS
commitments and four Tom points. No unrelated digest inputs are constrained. -/
def FrameSaltFibres {base : BbsEphRequest 4 6 6}
    {date : DateRangePortConfig 6} {pm : PolynomialPseudonymPortConfig 6 1}
    (ctx : RegisteredFrameContext base date pm) (digest : ByteArray → BindingDigest) : Prop :=
  ∀ D : Fin 6 → BlsG1, (∀ j, D j ≠ 0) →
    ∀ (T : Fin 4 → TomPoint) (m : ByteArray),
    frameDeviceMessage (ctx.deviceMessageFields D T 0) = some m →
    ∀ v : Nat, v = 0 ∨ v = p256Order →
    (Finset.univ.filter fun s : DeviceSignatureSalt =>
      (digest (bytes (saltPrefix m ++ frameUint 32 s.val))).val = v).card ≤ 2 ^ 254

theorem FrameSaltFibres.digestBound {base : BbsEphRequest 4 6 6}
    {date : DateRangePortConfig 6} {pm : PolynomialPseudonymPortConfig 6 1}
    {ctx : RegisteredFrameContext base date pm} {digest : ByteArray → BindingDigest}
    (small : FrameSaltFibres ctx digest) : DigestBound ctx digest := by
  intro D clean T msg framed
  let p := saltPrefix (msg 0)
  have hp := common_prefix (ctx.deviceMessageFields D T 0) msg framed
  have count := small D clean T (msg 0) (framed 0)
  let fibre (v : Nat) := Finset.univ.filter fun s : DeviceSignatureSalt =>
    (digest (bytes (p ++ frameUint 32 s.val))).val = v
  refine (Finset.card_le_card (t := fibre 0 ∪ fibre p256Order) ?_).trans
    ((Finset.card_union_le _ _).trans ((Nat.add_le_add (count 0 (Or.inl rfl))
      (count p256Order (Or.inr rfl))).trans (by decide)))
  intro s hs
  have h := zero_word _ (Finset.mem_filter.mp hs).2
  rw [hp s] at h
  simpa only [fibre, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] using h

/-- A context-free digest assumption supplies the count on every actual
registered frame, without any condition on the credential or its openings. -/
theorem SmallSaltFibres.digestBound {digest : ByteArray → BindingDigest}
    (small : SmallSaltFibres digest) {base : BbsEphRequest 4 6 6}
    {date : DateRangePortConfig 6} {pm : PolynomialPseudonymPortConfig 6 1}
    (ctx : RegisteredFrameContext base date pm) : DigestBound ctx digest := by
  apply FrameSaltFibres.digestBound
  intro D _ T m _
  exact small (saltPrefix m)

/-- A consistency witness for this count alone. The constant digest is
unsuitable for cryptography and says nothing about SHA-256 security. -/
theorem smallSaltFibres_consistent : ∃ digest, SmallSaltFibres digest := by
  refine ⟨fun _ => ⟨1, by decide⟩, ?_⟩
  intro p v hv
  rcases hv with rfl | rfl <;> simp [p256Order]

end DeviceBinding.AcceptedTranscript.G1.FourWalletRetry
