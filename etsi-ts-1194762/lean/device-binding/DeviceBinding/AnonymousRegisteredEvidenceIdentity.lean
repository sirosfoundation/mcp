-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredRecoveryGame

/-! Identities of a registered evidence value formed from an oldest row. -/
namespace DeviceBinding.AnonymousEnrollment.Search
open Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning
open OracleComp OracleSpec AcceptedTranscript Rewinding

variable {L limbs N width honest controlled : Nat} {State Nonce : Type}
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (schema : Schema L width limbs) (p : Profile)
variable (ctx : PublicPrefix schema I.PK BlsG1 State honest controlled)
variable (nonce : Nonce) (reads : List PrefixHashRead)
local notation "Row" => LayoutRow base × WalletLog honest
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled

/-- An evidence value retains the exact row list passed to its producer. -/
theorem registeredEvidence_some_rows (rows : List Row) (e : E)
    (evidenceEq : registeredEvidence base I schema p ctx nonce reads rows = some e) :
    e.rows = rows := by
  unfold registeredEvidence at evidenceEq
  cases h : rows.getLast? with
  | none => simp [h] at evidenceEq
  | some row =>
    simp [h] at evidenceEq
    cases evidenceEq
    rfl

/-- Encoding a reached evidence nonce yields precisely the byte original
of its oldest selected row. This works for an arbitrary sampled Nonce type. -/
theorem registeredEvidence_byteOriginal_oldest {S T U V : Nat}
    (encode : Nonce → ByteArray) (rows : List Row) (e : E)
    (z : PickedRows Row p limbs S T U V)
    (last : rows.getLast? = some z.original)
    (evidenceEq : registeredEvidence base I schema p ctx nonce reads rows = some e) :
    byteOriginal encode e.original =
      oldestOriginal base I schema p ctx (encode nonce) z.original := by
  unfold registeredEvidence at evidenceEq
  rw [last] at evidenceEq
  cases evidenceEq
  rfl

end DeviceBinding.AnonymousEnrollment.Search
