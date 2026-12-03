-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaJointRouter

/-! # Recognizing the device's field-challenge targets

The public XMD oracle accepts arbitrary byte strings. A typed device query
is recognized only if both its salt and its entire field transcript match.
-/
namespace DeviceBinding.SharedShaReplay
open SharedShaXmd

inductive FieldRole where
  | onCurve
  | link
  | pa (round : SMRound)
deriving DecidableEq

namespace FieldRole

def derivation {limbs reps : Nat} : FieldRole → DeviceDerivationAddress limbs reps
  | .onCurve => .inr (.inl ())
  | .link => .inr (.inr (.inl ()))
  | .pa i => .inr (.inr (.inr (.inr i)))

def tag : FieldRole → Fin 3
  | .onCurve => 0
  | .link => 1
  | .pa _ => 2

private def frameTag : FieldRole → ByteArray
  | .onCurve => deviceDST "on-curve-challenge"
  | .link => deviceDST "link-challenge"
  | .pa _ => deviceDST "pa-challenge"

private def fields (digest : BindingDigest) : FieldRole → List (String × ByteArray)
  | .onCurve | .link => digestFields digest
  | .pa i => digestFields digest ++ [("round", be 2 i.val)]

def target (d : BindingDigest) (role : FieldRole) : TargetKey :=
  (deviceFieldDST role.tag, frame role.frameTag (role.fields d))

theorem derivationAddress_target {limbs reps : Nat} (d : BindingDigest) (role : FieldRole) :
    derivationAddress d (role.derivation (limbs := limbs) (reps := reps)) =
      .xmd (role.target d).2 (role.target d).1 := by cases role <;> rfl

private def decodeDigest (role : FieldRole) (payload : ByteArray) : Option (BindingDigest × FieldRole) :=
  match readFrameWords role.frameTag [("M",32)] payload with
  | [w] => some (digestFromBE w, role)
  | _ => none

private def decodeRound (payload : ByteArray) : Option (BindingDigest × FieldRole) :=
  match readFrameWords (deviceDST "pa-challenge") [("M",32), ("round",2)] payload with
  | [w,i] =>
    let j := readBigNat i
    if h : j < 128 then some (digestFromBE w, .pa ⟨j,h⟩) else none
  | _ => none

private def decode (site : TargetKey) : Option (BindingDigest × FieldRole) :=
  if site.1 = deviceFieldDST 0 then decodeDigest .onCurve site.2
  else if site.1 = deviceFieldDST 1 then decodeDigest .link site.2
  else if site.1 = deviceFieldDST 2 then decodeRound site.2
  else none

private theorem digestFrame (role : FieldRole) (d : BindingDigest) :
    decodeDigest role (frame role.frameTag (digestFields d)) = some (d, role) := by
  have h := readFrameWords_frame role.frameTag (digestFields d)
  simp only [digestFields, List.map_cons, List.map_nil, be_size] at h
  unfold decodeDigest digestFields
  simp only [h, digestFromBE_be]

private theorem roundFrame (d : BindingDigest) (i : SMRound) :
    decodeRound (frame (deviceDST "pa-challenge") ((FieldRole.pa i).fields d)) = some (d,.pa i) := by
  let fs := [("M",be 32 d.val), ("round",be 2 i.val)]
  have h := readFrameWords_frame (deviceDST "pa-challenge") fs
  simp only [fs, List.map_cons, List.map_nil, be_size] at h
  have small := i.isLt
  have fits : i.val < 256 ^ 2 := by change i.val < 65536; omega
  have frameEq : (FieldRole.pa i).fields d = fs := rfl
  simp only [decodeRound, frameEq, fs, h, readBigNat_be 2 i.val fits, small, dite_true, digestFromBE_be]

private theorem decode_target (d : BindingDigest) (role : FieldRole) : decode (role.target d) = some (d,role) := by
  have h10 : deviceFieldDST 1 ≠ deviceFieldDST 0 := by decide
  have h20 : deviceFieldDST 2 ≠ deviceFieldDST 0 := by decide
  have h21 : deviceFieldDST 2 ≠ deviceFieldDST 1 := by decide
  cases role with
  | onCurve => simpa only [decode, target, tag, ite_true, fields] using digestFrame .onCurve d
  | link => simpa only [decode, target, tag, h10, ite_false, ite_true, fields] using digestFrame .link d
  | pa i => simpa only [decode, target, tag, h20, h21, ite_false, ite_true, frameTag] using roundFrame d i

/-- Reject unregistered fields, alternate salts, malformed length bytes,
unconsumed suffixes and out-of-range rounds by re-encoding the decoded site. -/
def read (site : TargetKey) : Option (BindingDigest × FieldRole) := do
  let (digest, role) ← decode site
  if site = role.target digest then some (digest, role) else none

theorem read_spec (site : TargetKey) (d : BindingDigest) (role : FieldRole) :
    read site = some (d, role) ↔ site = role.target d := by
  constructor
  · intro h
    unfold read at h
    obtain ⟨⟨d',r'⟩, _, output⟩ := Option.bind_eq_some_iff.mp h
    change (if site = r'.target d' then some (d',r') else none) = some (d,role) at output
    split at output
    next eq =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj output)
      exact eq
    next => cases output
  · rintro rfl
    simp [read, decode_target]

theorem target_injective :
    Function.Injective (fun site : BindingDigest × FieldRole => site.2.target site.1) := by
  rintro ⟨d,r⟩ ⟨e,s⟩ h
  exact Option.some.inj (((read_spec _ _ _).mpr rfl).symm.trans ((read_spec _ _ _).mpr h))

theorem registered_b0 (d : BindingDigest) (role : FieldRole) :
    readAuthenticationB0 (b0Key (role.target d).2 (role.target d).1) = some (role.target d) := by
  apply (readAuthenticationB0_spec _ _ _).2
  refine ⟨List.mem_append_right _ (List.mem_map.mpr ⟨role.tag, ?_, rfl⟩),rfl⟩
  simp

end FieldRole
end DeviceBinding.SharedShaReplay
