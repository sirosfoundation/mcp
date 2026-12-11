-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredIssuerPhysicalPrefixGame
import DeviceBinding.AnonymousRegisteredKeyedTableTrace

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

variable {L limbs N honest controlled : Nat} {State Nonce : Type} [SampleableType Nonce]
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (schema : Schema L base.transfer.bx limbs)
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
local notation "Ctx" => PublicPrefix schema I.PK BlsG1 State honest controlled

/-- The signer history emitted by the deterministic registered issuer body
is exactly the successful-vector list of its retained issuance records. -/
theorem registeredIssuerBody_history (pub : Fin honest → PublicKey) (k : I.K)
    (out : Option Ctx × List (Fin L → BLSScalar))
    (seen : out ∈ support (registeredIssuerBody base I schema choose pre pub k)) :
    out.2 = match out.1 with
      | none => []
      | some ctx => RegisteredIssuer.successfulVectors ctx.registry schema ctx.issued := by
  unfold registeredIssuerBody at seen
  rw [mem_support_bind_iff] at seen
  obtain ⟨controlledKeys,_,after⟩ := seen
  cases h : register pub controlledKeys with
  | none =>
    simp only [h, support_pure, Set.mem_singleton_iff] at after
    subst out
    rfl
  | some registry =>
    simp only [h, mem_support_bind_iff] at after
    obtain ⟨⟨state,issued⟩,_,result⟩ := after
    simp only [support_pure, Set.mem_singleton_iff] at result
    subst out
    rfl


local notation "GamePrefix" => ((Option Ctx × ((SharedShaXmd.Cache × LocalShakeCache) × List PrefixHashRead)) × List (Fin L → BLSScalar))

/-- Every reached BBS game prefix has exactly the successful signing history
of the retained issuance list. No refusal is inserted into that history. -/
theorem registeredLiveGame_history (pub : Fin honest → PublicKey) (k : I.K)
    (z : GamePrefix)
    (seen : z ∈ support ((simulateQ (signImpl I k)
      ((simulateQ (RegisteredIssuer.recordIssuerLabeledLive
        (G1 := BlsG1) (L := L) (replayAddress 0))
        (RegisteredIssuer.publicPrefixForwardRaw I schema choose pre pub (I.pk k))).run
        (((fun _ => none : SharedShaXmd.Cache),(fun _ => none : LocalShakeCache)),[]))).run [])) :
    z.2 = match z.1.1 with
      | none => []
      | some ctx => RegisteredIssuer.successfulVectors ctx.registry schema ctx.issued := by
  let P := simulateQ (labelMixedPort (replayAddress 0))
    (recordPrefix (registeredIssuerBody base I schema choose pre pub k))
  let target := ((((z.1.1,z.2),z.1.2.2),z.1.2.1.1),z.1.2.1.2)
  have law := RegisteredIssuer.publicPrefixForwardRaw_labeledLive_joint I schema choose pre
    pub k (replayAddress 0) (fun _ => none) (fun _ => none)
  change (fun (w : GamePrefix) => ((((w.1.1,w.2),w.1.2.2),w.1.2.1.1),w.1.2.1.2)) <$>
    (simulateQ (signImpl I k)
      ((simulateQ (RegisteredIssuer.recordIssuerLabeledLive (G1 := BlsG1) (L := L)
        (replayAddress 0))
        (RegisteredIssuer.publicPrefixForwardRaw I schema choose pre pub (I.pk k))).run
        (((fun _ => none : SharedShaXmd.Cache),(fun _ => none : LocalShakeCache)),[]))).run [] =
    evalMixed P (fun _ => none) (fun _ => none) at law
  have reached : target ∈ support (evalMixed P (fun _ => none) (fun _ => none)) := by
    rw [← law, support_map]
    exact ⟨z,seen,rfl⟩
  have h1 : target.1 ∈ support ((simulateQ stageSHA P).run (fun _ => none)) :=
    reached_of_simulateQ_run _ _ _ (by simpa only [evalMixed] using reached)
  have h2 : target.1.1 ∈ support P :=
    reached_of_simulateQ_run _ _ _ h1
  have h3 : target.1.1 ∈ support
      (recordPrefix (registeredIssuerBody base I schema choose pre pub k)) :=
    reached_of_simulateQ _ _ (by simpa only [P] using h2)
  have h4 : (z.1.1,z.2) ∈ support (registeredIssuerBody base I schema choose pre pub k) := by
    have projected : (z.1.1,z.2) ∈ support (Prod.fst <$>
        recordPrefix (registeredIssuerBody base I schema choose pre pub k)) := by
      rw [support_map]
      exact ⟨target.1.1,h3,rfl⟩
    simpa only [recordPrefix_forget] using projected
  exact registeredIssuerBody_history base I schema choose pre pub k (z.1.1,z.2) h4

end DeviceBinding.AnonymousEnrollment.Search
