-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.FourWalletVector
import DeviceBinding.G9RawDisclosures

/-! # Raw six-scalar issuance for the registered four-entry wallet -/

namespace DeviceBinding.AcceptedTranscript.FourWallet

open CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxRecDepth 8000

/-- All six registered kinds are SCALAR. The OCTETS branch of the general
encoder is unreachable on any admitted vector or checked disclosure. -/
private def scalarValue : RawIssuerMessage → BLSScalar := RawIssuerMessage.encode (fun _ => 0)

private def limbValues (M : Fin 6 → RawIssuerMessage) : List Nat :=
  List.ofFn (fun j : Fin 4 => (scalarValue (M j.succ.succ)).val)

/-- The date field fits the registered 17 bits independently of the request
interval. Any nonzero seed and any enrolled public key may be issued. -/
def policy : RegisteredIssuerPolicy 6 where
  kind _ := .scalar
  octetsToScalar _ := 0
  attributes M :=
    (scalarValue (M 0)).val < 2 ^ 17 ∧ 0 < (scalarValue (M 1)).val ∧
    ∃ (Q : P256Point) (hQ : Q ≠ 0), limbValues M =
      (canonicalDeviceEnrollment 128 (Or.inr (Or.inr rfl)) Q hQ).issuedLimbs

/-- The registered reader on the entire disclosure type, including malformed
or noncanonical words that are never disclosed in the all-hidden example. -/
theorem checkedMap :
    (fun (_ : Fin 6) (word : Octets) =>
      if word.length = 32 ∧ unsigned word < blsOrder then some (unsigned word : BLSScalar) else none) =
      policy.readDisclosed := by
  funext i word
  simp [RegisteredIssuerPolicy.readDisclosed, RegisteredIssuerPolicy.rawDisclosed,
    RegisteredIssuerPolicy.encode, policy, RawIssuerMessage.fits, RawIssuerMessage.encode,
    bytes, octets, ByteArray.size]
  split <;> rename_i h <;> simp [show bbsScalarOrder = blsOrder from rfl, h]

variable (d : {s : P256Scalar // s ≠ 0})

/-- The original canonical 32-octet words given to the pre-nonce issuer. -/
def rawMessages (i : Fin 6) : RawIssuerMessage :=
  .scalar (bytes (frameUint 32 (messages d i).val))

private theorem scalarRead (m : BLSScalar) :
    unsigned (octets (bytes (frameUint 32 m.val))) = m.val := by
  simpa [bytes, octets] using
    unsigned_frameUint 32 m.val (m.val_lt.trans (by decide : blsOrder < 256 ^ 32))

theorem raw_encode : (fun i => policy.encode (rawMessages d i)) = messages d := by
  funext i
  change (unsigned (octets (bytes (frameUint 32 (messages d i).val))) : BLSScalar) = _
  rw [scalarRead, ZMod.natCast_zmod_val]

/-- Admission is established on the raw input, including every word length
and field bound. The same device public key supplies the signed suffix. -/
theorem raw_admitted : policy.admits (rawMessages d) := by
  have decoded (i : Fin 6) : scalarValue (rawMessages d i) = messages d i := congrFun (raw_encode d) i
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    change (bytes (frameUint 32 (messages d i).val)).size = 32 ∧
      unsigned (octets (bytes (frameUint 32 (messages d i).val))) < blsOrder
    rw [scalarRead]
    exact ⟨by simp [ByteArray.size, bytes, frameUint_length], (messages d i).val_lt⟩
  · rw [decoded, messages_date]
    decide
  · rw [decoded, messages_seed]
    decide
  · let _ := p256ScalarModule p256_order_annihilates
    refine ⟨d.val • p256Generator, smul_ne_zero d.property p256Generator_ne_zero, ?_⟩
    unfold limbValues
    simp only [decoded]
    exact messages_limbs d

private theorem registeredLimbs {M : Fin 6 → RawIssuerMessage} (accepted : policy.admits M) :
    IsDeviceEncoding 128 (limbValues M) := by
  obtain ⟨Q, hQ, eq⟩ := accepted.2.2.2
  rw [eq]
  exact (canonicalDeviceEnrollment 128 (Or.inr (Or.inr rfl)) Q hQ).issued

/-- The registered widths constrain scalar values, while all original words
occupy 32 octets in the G9 issuer representation. -/
theorem scalar_widths {M : Fin 6 → RawIssuerMessage} (accepted : policy.admits M) :
    (policy.encode (M 0)).val < 2 ^ 17 ∧ (policy.encode (M 1)).val < 2 ^ 255 ∧
    ∀ j : Fin 4, (policy.encode (M j.succ.succ)).val < 2 ^ 128 := by
  refine ⟨accepted.2.1, (policy.encode (M 1)).val_lt.trans (by decide), ?_⟩
  intro j
  exact (registeredLimbs accepted).2.2.1 _ (List.mem_ofFn.mpr ⟨j, rfl⟩)

variable (base : BbsEphRequest 4 6 6)

/-- The seed handler reads the scalar at the signed pseudonym position. -/
theorem seedChecks (pm : PolynomialPseudonymPortConfig 6 1)
    (indexes : base.layout.layout.indexes = id) (seed : pm.positions 0 = 1) :
    ∀ M, policy.admits M → ∀ i, policy.encode (M (base.layout.layout.indexes (pm.positions i))) ≠ 0 := by
  intro M accepted i
  rw [indexes, Subsingleton.elim i (0 : Fin 1), seed, id_eq]
  intro zero
  have pos : 0 < (policy.encode (M 1)).val := accepted.2.2.1
  rw [zero, ZMod.val_zero] at pos
  exact (lt_irrefl _ pos)

/-- The layout's signed device indices come from the actual core position
map, in little-endian limb order. -/
theorem deviceChecks (indexes : base.layout.layout.indexes = id)
    (positions : ∀ j, base.layout.layout.position j = j.succ.succ) (width : base.transfer.bx = 128) :
    ∀ M, policy.admits M → IsDeviceEncoding base.transfer.bx
      (List.ofFn fun j => (policy.encode (M (base.layout.layout.limbsSignedIndex j))).val) := by
  intro M accepted
  have signed (j : Fin 4) : base.layout.layout.limbsSignedIndex j = j.succ.succ := by
    rw [← base.layout.layout.atPosition, indexes, id_eq, positions]
  simp only [signed, width]
  exact registeredLimbs accepted

end DeviceBinding.AcceptedTranscript.FourWallet
