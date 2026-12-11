-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredEvidenceIdentity

/-! Prefix fields retained by an actual registered evidence value. -/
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

/-- Registration, issuer, nonce, and pre-nonce reads in evidence are exactly
those of its successful setup; the oldest row only determines the wire/log. -/
theorem registeredEvidence_prefix (rows : List Row) (e : E)
    (evidenceEq : registeredEvidence base I schema p ctx nonce reads rows = some e) :
    e.original.registry = ctx.registry ∧
    e.original.issuerKey = ctx.issuerKey ∧
    e.original.issuerDomain = ctx.domain ∧
    e.original.nonce = nonce ∧
    e.preNonceReads = reads := by
  unfold registeredEvidence at evidenceEq
  cases h : rows.getLast? with
  | none => simp [h] at evidenceEq
  | some row =>
    simp [h] at evidenceEq
    cases evidenceEq
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end DeviceBinding.AnonymousEnrollment.Search
