-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.MixedDeviceExtractor
import Mathlib.Data.List.OfFn

/-! # Logical device addresses on a canonical compact domain

Fix the verifier request, selected credential/schema and transfer configuration.
The logical key is the unhashed device message and the five remaining binding
fields. `T` occurs in the message's plugin statement. It therefore is decoded
from the statement and is absent from the compact first-message type. This
makes the logical address injective even on arbitrary pairs of independently
chosen canonical statements and first messages, as `StarSetting` requires.

The byte reader must correspond to the certified ACL2 point and transcript
parsers. Its results supply the selected core commitment vector from `env` in
core order and `T` in limb order. This module checks the fixed request fields
and selects the ordered EV-3 view using the schema's fixed core positions. It
makes no injectivity assumption on the hash of the device message or binding
transcript. Matching a concrete registry instance requires that the checked
schema yields the fixed limb width, profile, transfer configuration and core
positions, and that ACL2's canonical point values correspond to the Lean group
values at those positions.
-/

namespace DeviceBinding

/-- The five raw fields after the message digest in the actual binding transcript. -/
structure DeviceBindingTailBytes where
  noncePoint : ByteArray
  transfers : ByteArray
  onCurve : ByteArray
  link : ByteArray
  scalarMultiplication : ByteArray
  deriving DecidableEq

/-- The decoded first messages outside of `T`. Link includes the linked point pair. -/
structure DeviceAnnouncementTail (G1 Tom : Type) (limbs reps : Nat) where
  noncePoint : P256Point
  transferG1 : Fin limbs → Fin reps → G1
  transferTom : Fin limbs → Fin reps → Tom
  onCurve : OnCurve.First Tom
  linkedPoint : Tom × Tom
  link : PAAnnouncement Tom
  sm : SMRound → SMFirst Tom

def DeviceAnnouncementTail.withTom {G1 Tom : Type} {limbs reps : Nat}
    (c : DeviceAnnouncementTail G1 Tom limbs reps) (T : Fin limbs → Tom) :
    DeviceAnnouncements G1 Tom limbs reps :=
  ⟨c.noncePoint, T, c.transferG1, c.transferTom, c.onCurve, c.linkedPoint, c.link, c.sm⟩

def DeviceAnnouncements.bindingTail {G1 Tom : Type} {limbs reps : Nat}
    (c : DeviceAnnouncements G1 Tom limbs reps) : DeviceAnnouncementTail G1 Tom limbs reps :=
  ⟨c.noncePoint, c.transferG1, c.transferTom, c.onCurve, c.linkedPoint, c.link, c.sm⟩

@[simp] theorem bindingTail_withTom {G1 Tom : Type} {limbs reps : Nat}
    (c : DeviceAnnouncements G1 Tom limbs reps) : c.bindingTail.withTom c.tom = c := by
  cases c
  rfl

/-- Fields fixed by the validated device plugin request, and the EV-3 positions for its view. -/
structure FixedDeviceRequest (limbs coreCount : Nat) where
  pluginIndex : Nat
  attributeName : ByteArray
  params : ByteArray
  nonce : ByteArray
  corePosition : Fin limbs → Fin coreCount

/-- Parsed A.7.2.6 message fields. The core commitments belong to the selected credential in `env`. -/
structure DecodedDeviceMessage (G1 Tom : Type) (limbs coreCount : Nat) where
  pluginId : ByteArray
  pluginIndex : Nat
  attributeName : ByteArray
  params : ByteArray
  env : ByteArray
  nonce : ByteArray
  nh : ByteArray
  coreCommitments : Fin coreCount → G1
  tom : Fin limbs → Tom

structure DeviceCanonicalCodecs (G1 Tom : Type) (limbs reps coreCount : Nat) where
  request : FixedDeviceRequest limbs coreCount
  readMessage : ByteArray → Option (DecodedDeviceMessage G1 Tom limbs coreCount)
  readTail : DeviceBindingTailBytes → Option (DeviceAnnouncementTail G1 Tom limbs reps)

abbrev LogicalDeviceKey := ByteArray × DeviceBindingTailBytes

namespace DeviceCanonicalCodecs

variable {G1 Tom : Type} {limbs reps coreCount : Nat}
variable (codec : DeviceCanonicalCodecs G1 Tom limbs reps coreCount)

def matchesRequest (m : DecodedDeviceMessage G1 Tom limbs coreCount) : Prop :=
  m.pluginId = "ecdsa-pop/1".toUTF8 ∧ m.pluginIndex = codec.request.pluginIndex ∧
    m.attributeName = codec.request.attributeName ∧ m.params = codec.request.params ∧
    m.nonce = codec.request.nonce

/-- Retain a parsed message only at the fixed plugin entry. The environment is decoded by
    `readMessage`, since the commitments and disclosures can vary within this request. -/
def decodeMessage (msg : ByteArray) : Option (DecodedDeviceMessage G1 Tom limbs coreCount) := do
  let m ← codec.readMessage msg
  if m.pluginId = "ecdsa-pop/1".toUTF8 ∧ m.pluginIndex = codec.request.pluginIndex ∧
      m.attributeName = codec.request.attributeName ∧ m.params = codec.request.params ∧
      m.nonce = codec.request.nonce then some m else none

theorem decodeMessage_matches {msg : ByteArray} {m : DecodedDeviceMessage G1 Tom limbs coreCount}
    (h : codec.decodeMessage msg = some m) : codec.matchesRequest m := by
  unfold decodeMessage at h
  cases hr : codec.readMessage msg with
  | none => simp [hr] at h
  | some d =>
      rw [hr] at h
      change (if _ then some d else none) = some m at h
      split at h
      next hscope =>
        cases h
        exact hscope
      next => contradiction

/-- A successfully decoded statement byte string. Its decoded value is determined by the key. -/
abbrev Stmt := {msg : ByteArray // ∃ m, codec.decodeMessage msg = some m}

/-- A successfully decoded binding tail. It carries no independently chosen `T`. -/
abbrev First := {tail : DeviceBindingTailBytes // ∃ a, codec.readTail tail = some a}

noncomputable def Stmt.decoded (s : codec.Stmt) : DecodedDeviceMessage G1 Tom limbs coreCount :=
  Classical.choose s.property

noncomputable def First.decoded (c : codec.First) : DeviceAnnouncementTail G1 Tom limbs reps :=
  Classical.choose c.property

theorem stmt_decodes (s : codec.Stmt) : codec.decodeMessage s.val = some (Stmt.decoded codec s) :=
  Classical.choose_spec s.property

theorem first_decodes (c : codec.First) : codec.readTail c.val = some (First.decoded codec c) :=
  Classical.choose_spec c.property

theorem stmt_matches (s : codec.Stmt) : codec.matchesRequest (Stmt.decoded codec s) :=
  codec.decodeMessage_matches (codec.stmt_decodes s)

/-- Use the fixed request's ordered EV-3 position vector, with no free statement commitments. -/
noncomputable def nativeStatement (s : codec.Stmt) (bx : Nat) : DeviceSlotStatement G1 limbs :=
  ⟨⟨bx, List.ofFn (fun j => (Stmt.decoded codec s).coreCommitments (codec.request.corePosition j)),
    s.val⟩, List.length_ofFn⟩

theorem nativeStatement_commitment (s : codec.Stmt) (bx : Nat) (j : Fin limbs) :
    (codec.nativeStatement s bx).val.commitments[j.val]'(by simpa only [
      (codec.nativeStatement s bx).property] using j.isLt) =
      (Stmt.decoded codec s).coreCommitments (codec.request.corePosition j) := by
  simp [nativeStatement]

/-- Rebuild the announcements using `T` from the message and the remaining first messages from
    the decoded binding tail. -/
noncomputable def nativeFirst (s : codec.Stmt) (c : codec.First) :
    DeviceAnnouncements G1 Tom limbs reps :=
  (First.decoded codec c).withTom (Stmt.decoded codec s).tom

/-- The logical key uses exactly the unhashed message and binding tail bytes. -/
def hashIn (s : codec.Stmt) (c : codec.First) : LogicalDeviceKey := (s.val, c.val)

/-- The device case of `StarSetting.hashIn_inj` at the logical key. -/
theorem hashIn_inj {s s' : codec.Stmt} {c c' : codec.First}
    (h : codec.hashIn s c = codec.hashIn s' c') : s = s' ∧ c = c' :=
  ⟨Subtype.ext (congrArg Prod.fst h), Subtype.ext (congrArg Prod.snd h)⟩

/-- Use the logical address in the mixed layout's device summand. -/
def mixedHashIn (s : codec.Stmt) (c : codec.First) : (ByteArray × ByteArray) ⊕ LogicalDeviceKey :=
  .inr (codec.hashIn s c)

theorem mixedHashIn_inj {s s' : codec.Stmt} {c c' : codec.First}
    (h : codec.mixedHashIn s c = codec.mixedHashIn s' c') : s = s' ∧ c = c' :=
  codec.hashIn_inj (Sum.inr.inj h)

/-- On parsed bytes, the deterministic reconstruction yields the native verifier's first message. -/
theorem nativeFirst_of_decoding (s : codec.Stmt) (c : codec.First)
    (native : DeviceAnnouncements G1 Tom limbs reps)
    (hT : (Stmt.decoded codec s).tom = native.tom)
    (hTail : codec.readTail c.val = some native.bindingTail) :
    codec.nativeFirst s c = native := by
  have h := Option.some.inj ((codec.first_decodes c).symm.trans hTail)
  rw [nativeFirst, hT, h]
  exact bindingTail_withTom native

end DeviceCanonicalCodecs

end DeviceBinding
