-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousFixedPathSupport
import DeviceBinding.AnonymousTwoEnrollmentIssuance
import DeviceBinding.AnonymousMatchedReadback

namespace DeviceBinding.AnonymousEnrollment

open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket
open SharedShaReplay.AuxiliaryCommon

variable {L width limbs : Nat} {G1 PK Nonce : Type}

/-- The original public verification succeeds after exactly one credential
issue for each of the two enrolled keys. Owners in this event are private log
metadata and never enter the verifier. -/
def TwoEnrollmentAccepted {schema : Schema L width limbs}
    (result : Option (Original schema PK Nonce G1 2 0)) : Prop :=
  ∃ (out : Original schema PK Nonce G1 2 0) (alice bob : Issuance out.registry schema),
    result = some out ∧ alice.owner = .inl 0 ∧ bob.owner = .inl 1 ∧
      out.issued = [bob, alice] ∧ out.Accepts

private theorem fixedPublic_pure {A : Type} (sha : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (out : A) :
    fixedPublic sha shake (pure out) = pure out := by
  simp [fixedPublic, fixedMixedShake]

private theorem fixedPublic_liftComp {A : Type} (sha : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (P : ProbComp A) :
    fixedPublic sha shake (liftComp P MixedPublicReads) = P := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q cont ih =>
    rw [liftComp_bind, fixedPublic_bind, liftComp_query]
    exact bind_congr fun r => ih r

private theorem fixedPublic_evalRead {A : Type} (sha : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (P : OracleComp VerifierReads A) :
    fixedPublic sha shake (runReader P) = pure (evalVerifierReads sha shake P) := by
  have fixedShake : fixedMixedShake shake (runReader P) = runVerifierReads shake P := by
    induction P using OracleComp.inductionOn with
    | pure _ => rfl
    | query_bind q next ih =>
      cases q with
      | inl key =>
        simp only [fixedMixedShake, runReader, runVerifierReads, simulateQ_bind, simulateQ_spec_query,
          Signing.ReplayAuxiliary.resolve, raw] at ih ⊢
        exact bind_congr ih
      | inr key =>
        simpa only [fixedMixedShake, runReader, runVerifierReads, simulateQ_bind, simulateQ_spec_query,
          Signing.ReplayAuxiliary.resolve, pure_bind] using ih (shake key)
  rw [fixedPublic, fixedShake, runVerifierReads_fixed]

private abbrev CredentialPair (G1 : Type) := Option (G1 × BLSScalar) × Option (G1 × BLSScalar)

variable [SampleableType Nonce]

/-- Extend the concrete two-key registration and issuance path by one
supported wallet output and one successful read of its actual wire. -/
theorem twoEnrollmentAccepted_of_fixedRead (I : Issuer BLSScalar G1 L) (schema : Schema L width limbs)
    (other : Fin 2 → Fin L → BLSScalar) (profile : Profile)
    (read : Mode1Reader I.PK Nonce G1 L limbs)
    (wallet : CredentialPair G1 → Nonce → OracleComp (WalletClient 2) ByteArray)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (registry : Registry 2 0)
    (registered : register (honestPublicKey ∘ twoEnrollmentKeys) Fin.elim0 = some registry)
    (key : I.K) (issuerKey : key ∈ support I.keyGen)
    (sigAlice sigBob : G1 × BLSScalar)
    (alice : I.sign key (enrolledMessages schema (registry.publicKey (.inl 0)) (other 0)) = some sigAlice)
    (bob : I.sign key (enrolledMessages schema (registry.publicKey (.inl 1)) (other 1)) = some sigBob)
    (nonce : Nonce) (sampled : nonce ∈ support ($ᵗ Nonce))
    (wire : ByteArray) (logs : Logs 2)
    (produced : (wire, logs) ∈ support (fixedPublic sha shake
      (runWallet twoEnrollmentKeys (wallet (some sigAlice, some sigBob) nonce) (fun _ => []))))
    (view : AcceptedView G1 L limbs)
    (verified : evalVerifierReads sha shake (read profile (I.pk key) nonce wire) = some view) :
    0 < Pr{let result ← (runOriginal I schema profile read (fun _ => pure Fin.elim0)
      (fun _ => issueBoth schema other) wallet)}[TwoEnrollmentAccepted result] := by
  obtain ⟨entryAlice, entryBob, ownerAlice, ownerBob, _, _, _, _, issued⟩ :=
    issueBoth_exact I key registry schema other sigAlice sigBob alice bob
  let out : Original schema I.PK Nonce G1 2 0 :=
    ⟨registry, [entryBob, entryAlice], I.pk key, I.dom (I.pk key), profile, nonce, wire,
      some ⟨view, sha view.target.message⟩, logs⟩
  unfold runOriginal
  apply runMixedPublic_prEvent_pos_of_fixedPublic sha shake _ _ (by simp)
  refine ⟨some out, ?_, ⟨out, entryAlice, entryBob, rfl, ownerAlice, ownerBob, rfl, rfl⟩⟩
  unfold originalRun
  rw [fixedPublic_bind, fixedPublic_liftComp, mem_support_bind_iff]
  refine ⟨twoEnrollmentKeys, twoEnrollmentKeys_supported, ?_⟩
  rw [fixedPublic_bind, fixedPublic_pure, pure_bind, registered]
  rw [fixedPublic_bind, fixedPublic_liftComp, mem_support_bind_iff]
  refine ⟨key, issuerKey, ?_⟩
  rw [fixedPublic_bind, issued, fixedPublic_pure, pure_bind]
  rw [fixedPublic_bind, fixedPublic_liftComp, mem_support_bind_iff]
  refine ⟨nonce, sampled, ?_⟩
  rw [fixedPublic_bind, mem_support_bind_iff]
  refine ⟨(wire, logs), produced, ?_⟩
  rw [fixedPublic_bind, fixedPublic_evalRead, verified, pure_bind]
  simp [fixedPublic, fixedMixedShake, Signing.ReplayAuxiliary.resolve, Signing.Table.fixed, out]

open AcceptedTranscript CanonicalFourSlot in
/-- A successful full callback and selection of the same original wire give
the exact view returned by the registered anonymous reader. -/
theorem registeredMode1Reader_eval_of_source {PK : Type} {coreCount : Nat}
    (base : BbsEphRequest limbs coreCount L)
    (req : Profile → PK → ByteArray → AnnexPresentationRequest)
    (full : Profile → PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (profile : Profile) (pk : PK) (nonce wire : ByteArray) (envelope : Octets)
    (registration : AnnexRequestRegistration base (req profile pk nonce))
    (selected : BbsEphOutput registration.native)
    (source : evalVerifierReads sha shake (full profile pk nonce wire) = some envelope)
    (parsed : readRegisteredBbsEphOutput base (req profile pk nonce) envelope wire = some ⟨registration, selected⟩) :
    evalVerifierReads sha shake (registeredMode1Reader base req full profile pk nonce wire) =
      some (canonicalAcceptedView (bbsEphDevicePort registration.native) selected selected.bbs.statement.domain
        (registration.native.layout.layout.indexes ∘ registration.native.layout.layout.position)) := by
  unfold registeredMode1Reader evalVerifierReads
  rw [simulateQ_map]
  change ((do
    let env ← evalVerifierReads sha shake (full profile pk nonce wire)
    let ⟨reg, out⟩ ← readRegisteredBbsEphOutput base (req profile pk nonce) env wire
    pure (canonicalAcceptedView (bbsEphDevicePort reg.native) out out.bbs.statement.domain
      (reg.native.layout.layout.indexes ∘ reg.native.layout.layout.position))) : Option _) = _
  rw [source]
  simp only [Option.bind_eq_bind, Option.bind_some, parsed]
  rfl

end DeviceBinding.AnonymousEnrollment
