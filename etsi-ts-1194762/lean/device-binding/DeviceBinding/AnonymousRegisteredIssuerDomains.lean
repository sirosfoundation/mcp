-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredIssuerGameEvidence
import DeviceBinding.AnonymousRegisteredIssuerLog

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {L limbs N honest controlled : Nat} {State Nonce : Type} [SampleableType Nonce]
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (schema : Schema L base.transfer.bx limbs)
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
local notation "Ctx" => PublicPrefix schema I.PK BlsG1 State honest controlled

/-- Every issued row in a reached keyed issuer body has the sampled key domain. -/
theorem registeredIssuerBody_domains (pub : Fin honest → PublicKey) (k : I.K)
    (ctx : Ctx) (hist : List (Fin L → BLSScalar))
    (seen : (some ctx,hist) ∈ support (registeredIssuerBody base I schema choose pre pub k)) :
    ctx.issuerKey = I.pk k ∧ ctx.domain = I.dom (I.pk k) ∧
      ∀ row ∈ ctx.issued, row.record.domain = I.dom (I.pk k) := by
  unfold registeredIssuerBody at seen
  rw [mem_support_bind_iff] at seen
  obtain ⟨controlledKeys,_,after⟩ := seen
  cases h : register pub controlledKeys with
  | none => simp [h] at after
  | some registry =>
    simp only [h, mem_support_bind_iff] at after
    obtain ⟨⟨state,issued⟩,issuedSeen,result⟩ := after
    simp only [support_pure, Set.mem_singleton_iff] at result
    have ctxEq : ctx = ⟨registry,I.pk k,I.dom (I.pk k),state,issued⟩ := by
      exact Option.some.inj (Prod.mk.inj result).1
    subst ctx
    exact ⟨rfl,rfl,RegisteredIssuer.issueStep_domain I registry schema k
      (pre (I.pk k) registry.publicKey) [] (by simp) issuedSeen⟩

end DeviceBinding.AnonymousEnrollment.Search
