-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AcceptedBlsPoints

/-! # The registered wallet's concrete BLS issuer key -/

namespace DeviceBinding.AcceptedTranscript.FourWallet

def issuerKey (pk : BlsG2) : Octets := octets (encodeBlsG2Point pk.val)

/-- The compressed E2 word occupies 96 octets, including the identity encoding. -/
theorem issuerKey_length (pk : BlsG2) : (issuerKey pk).length = 96 := by
  unfold issuerKey
  cases pk.val with
  | zero => rfl
  | some x y _ =>
    have width := frameUint_length 48 x.im.val
    cases framed : frameUint 48 x.im.val with
    | nil => simp [framed] at width
    | cons _ tail =>
      rw [framed, List.length_cons] at width
      -- The flags replace the first imaginary-coordinate byte without adding a byte.
      have flagged (flag : UInt8) :
          (octets (bytes (flag :: (tail ++ frameUint 48 x.re.val)))).length = 96 := by
        simp [octets, bytes, frameUint_length]
        omega
      rw [encodeBlsG2Point, framed, List.cons_append]
      exact flagged _

/-- The nonidentity key placed in the credential is recovered by the issuer reader. -/
theorem issuerKey_read (pk : BlsG2) (h : pk.val ≠ 0) :
    readBlsIssuerKey (bytes (issuerKey pk)) = some pk := by
  rw [issuerKey, bytes_octets]
  exact readBlsIssuerKey_encode pk h

/-- Nonzero issuer secrets on a nonidentity base produce admissible issuer points. -/
theorem issuer_nonzero (x : BLSScalar) (bp : BlsG2) (hx : x ≠ 0) (hb : bp ≠ 0) :
    (x • bp).val ≠ 0 :=
  fun eq => smul_ne_zero hx hb (Subtype.ext eq)

end DeviceBinding.AcceptedTranscript.FourWallet
