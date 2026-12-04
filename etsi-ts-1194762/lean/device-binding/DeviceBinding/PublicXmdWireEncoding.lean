-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaXmd
import DeviceBinding.AcceptedTranscript

namespace DeviceBinding.SharedShaXmd
open AcceptedTranscript

private theorem i2osp_digits (w n : Nat) :
    frameUint w n = List.ofFn (fun j : Fin w => UInt8.ofNat (n / 256 ^ (w-1-j.val))) := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih =>
    rw [frameUint, ih, List.ofFn_succ_last]
    congr 1
    · congr 1
      funext j
      dsimp
      rw [Nat.div_div_eq_div_mul]
      have h : w-j.val = (w-1-j.val)+1 := by omega
      rw [h, pow_succ]
      simp only [Nat.mul_comm]
    · simp

/-- Each block re-encodes the integer seed as exactly 32 big-endian
octets, followed by its one-octet counter and normalized DST. -/
theorem blockKey_octets (seed : Nat) (round : UInt8) (dst : ByteArray) :
    octets (blockKey seed round dst) =
      frameUint 32 seed ++ [round] ++ octets dst ++ [UInt8.ofNat dst.size] := by
  change ((⟨Array.ofFn fun i : Fin 32 => UInt8.ofNat (seed >>> (8 * (31 - i.val)))⟩ : ByteArray).push round
    ++ dst.push (UInt8.ofNat dst.size)).data.toList = _
  rw [i2osp_digits]
  simp [ByteArray.push, octets, Nat.shiftRight_eq_div_pow, pow_mul]

/-- The first address has the original octets of the message between
the zero pad and the length and separator fields. -/
theorem b0Key_octets (msg dst : ByteArray) :
    octets (b0Key msg dst) = List.replicate 64 0 ++ octets msg ++ [0,48,0] ++
      octets dst ++ [UInt8.ofNat dst.size] := by
  simp [octets, b0Key, dstPrime, ByteArray.push, List.append_assoc]

/-- Word-oriented transcription of the source XMD on the same list-indexed
SHA table. Only primitive addresses are looked up. -/
def sourceFixedExpand (sha : Octets → BindingDigest) (msg dst : Octets) : Nat :=
  let normalized := dst ++ [UInt8.ofNat dst.length]
  let b0 := sha (List.replicate 64 0 ++ msg ++ [0,48,0] ++ normalized)
  let b1 := sha (frameUint 32 b0.val ++ [1] ++ normalized)
  let b2 := sha (frameUint 32 (b0.val ^^^ b1.val) ++ [2] ++ normalized)
  b1.val * 2^128 + b2.val / 2^128

/-- All three native calls address the same cells as the byte-list source
interpretation, including the XOR-dependent third address. -/
theorem fixedExpand_sourceWords (sha : Octets → BindingDigest) (msg dst : ByteArray) :
    (toFieldWord (fixedExpand (fun key => sha (octets key)) msg dst)).val =
      sourceFixedExpand sha (octets msg) (octets dst) := by
  simp only [fixedExpand, toFieldWord_output_val, sourceFixedExpand, b0Key_octets,
    blockKey_octets, List.append_assoc]
  rfl

end DeviceBinding.SharedShaXmd

#print axioms DeviceBinding.SharedShaXmd.blockKey_octets
#print axioms DeviceBinding.SharedShaXmd.fixedExpand_sourceWords
