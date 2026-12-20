-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AcceptedBbsEphPort

/-! # A canonical device port across sampled request nonces

The game samples its nonce after issuance. All outputs therefore share a
single statement type. The logical hash key and ECDSA message remain the
exact original octets. Only the *internal* fixed-nonce comparison of the
canonical codec is neutralized; the game checks its sampled nonce against
the unmodified parser result. -/

namespace DeviceBinding.AcceptedTranscript.G9
open CanonicalFourSlot

variable {limbs coreCount L : Nat} (base : BbsEphRequest limbs coreCount L)

def atNonce (n : ByteArray) : BbsEphRequest limbs coreCount L := {base with nonce := n}

def deviceCodec : DeviceCanonicalCodecs BlsG1 TomPoint limbs base.transfer.reps coreCount :=
  let fixed := (atNonce base ByteArray.empty).codec
  { fixed with readMessage := fun raw =>
      (fixed.readMessage raw).map (fun d => {d with nonce := ByteArray.empty}) }

private theorem decode_fixed {n : ByteArray} (s : (atNonce base n).codec.Stmt) :
    let fixed := (atNonce base n).codec
    fixed.readMessage s.val = some (DeviceCanonicalCodecs.Stmt.decoded fixed s) := by
  let c := (atNonce base n).codec
  have h := c.stmt_decodes s
  change (c.readMessage s.val >>= _) = some _ at h
  obtain ⟨d,hd,rest⟩ := Option.bind_eq_some_iff.mp h
  have same : d = DeviceCanonicalCodecs.Stmt.decoded c s := by
    split at rest <;> simp_all
  exact hd.trans (congrArg some same)

private theorem varying_decode {n : ByteArray} (s : (atNonce base n).codec.Stmt) :
    let c := (atNonce base n).codec
    (deviceCodec base).decodeMessage s.val = some {DeviceCanonicalCodecs.Stmt.decoded c s with nonce := ByteArray.empty} := by
  let c := (atNonce base n).codec
  have good := c.stmt_matches s
  rcases good with ⟨hId,hIndex,hName,hParams,_⟩
  have orig := decode_fixed base s
  change ((c.readMessage s.val).map _ >>= _) = some _
  rw [orig]
  simp only [Option.map_some]
  exact ite_eq_left ⟨hId,hIndex,hName,hParams,rfl⟩

def toDeviceStmt {n : ByteArray} (s : (atNonce base n).codec.Stmt) : (deviceCodec base).Stmt :=
  ⟨s.val, _, varying_decode base s⟩

theorem decoded_toDeviceStmt {n : ByteArray} (s : (atNonce base n).codec.Stmt) :
    DeviceCanonicalCodecs.Stmt.decoded (deviceCodec base) (toDeviceStmt base s) =
      {DeviceCanonicalCodecs.Stmt.decoded (atNonce base n).codec s with nonce := ByteArray.empty} :=
  Option.some.inj (((deviceCodec base).stmt_decodes (toDeviceStmt base s)).symm.trans (varying_decode base s))

def deviceNonce (s : (deviceCodec base).Stmt) : Option ByteArray :=
  ((atNonce base ByteArray.empty).codec.readMessage s.val).map (·.nonce)

theorem deviceNonce_original {n : ByteArray} (s : (atNonce base n).codec.Stmt) :
    deviceNonce base (toDeviceStmt base s) = some n := by
  change ((atNonce base n).codec.readMessage s.val).map _ = _
  rw [decode_fixed base s]
  exact congrArg some ((atNonce base n).codec.stmt_matches s).2.2.2.2

theorem nativeStatement_original {n : ByteArray} (s : (atNonce base n).codec.Stmt) (bx : Nat) :
    (deviceCodec base).nativeStatement (toDeviceStmt base s) bx = (atNonce base n).codec.nativeStatement s bx := by
  apply Subtype.ext
  simp only [DeviceCanonicalCodecs.nativeStatement, decoded_toDeviceStmt]
  rfl

theorem nativeFirst_original {n : ByteArray} (s : (atNonce base n).codec.Stmt) (a : (atNonce base n).codec.First) :
    (deviceCodec base).nativeFirst (toDeviceStmt base s) a = (atNonce base n).codec.nativeFirst s a := by
  simp only [DeviceCanonicalCodecs.nativeFirst, decoded_toDeviceStmt]
  rfl

def runtimeDevicePort {Out : Type} (original : Out → Σ n : ByteArray, BbsEphOutput (atNonce base n)) :
    CanonicalDevicePort (deviceCodec base) Out where
  statement o := toDeviceStmt base ((bbsEphDevicePort (atNonce base (original o).1)).statement (original o).2)
  first o := (bbsEphDevicePort (atNonce base (original o).1)).first (original o).2
  response o := (bbsEphDevicePort (atNonce base (original o).1)).response (original o).2

theorem portNonce_original {Out : Type} (original : Out → Σ n : ByteArray, BbsEphOutput (atNonce base n)) (o : Out) :
    deviceNonce base ((runtimeDevicePort base original).statement o) = some (original o).1 :=
  deviceNonce_original base _

end DeviceBinding.AcceptedTranscript.G9
