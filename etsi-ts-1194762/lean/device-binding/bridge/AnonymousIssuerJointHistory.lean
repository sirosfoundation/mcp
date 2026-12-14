-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerReaderBoundary
import AnonymousIssuerDomain

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open ConfiguredRawFamily RegisteredCurves CommonEvidence
open SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
open Signing.ReplayAuxiliary (baseCost)
open scoped Classical

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
variable {L limbs N : Nat} {base : BbsEphRequest limbs N L}

namespace JointRegistration


variable {honest controlled : Nat} {Nonce State : Type} [SampleableType Nonce]
variable (p : Profile) (S T U V : Nat)

private theorem play_issuer (b : Session L limbs N honest controlled Nonce State)
    (pub : Fin honest → PublicKey)
    {e : RegisteredEvidence b.schema b.spec b.I.PK Nonce honest controlled}
    (seen : some e ∈ support (play b p S T U V pub)) :
    ∃ k ∈ support b.I.keyGen, e.original.issuerKey = b.I.pk k ∧
       e.original.issuerDomain = b.I.dom (b.I.pk k) ∧
       ∀ row ∈ e.original.issued, row.record.domain = b.I.dom (b.I.pk k) := by
  simp only [play,registeredReplayClient,mem_support_bind_iff] at seen
  obtain ⟨⟨_ | ⟨st,n,prior⟩,shake⟩, setupSeen, reached⟩ := seen
  · simp at reached
  simp only [mem_support_bind_iff] at reached
  obtain ⟨words, _, z, _, eq⟩ := reached
  simp only [support_pure,Set.mem_singleton_iff] at eq
  unfold registeredEvidence at eq
  obtain ⟨row, _, he⟩ := Option.bind_eq_some_iff.mp eq.symm
  rw [←Option.some.inj he]
  have inner := reached_of_simulateQ_run _ _ _ (reached_of_simulateQ _ _ setupSeen)
  simp only at inner
  unfold registeredSetup at inner
  rw [mem_support_bind_iff] at inner
  obtain ⟨⟨prepared, reads'⟩, hprep, after⟩ := inner
  cases prepared with
  | none => simp at after
  | some q =>
    simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff,Option.some.injEq,Prod.mk.injEq] at after
    obtain ⟨_,_,rfl,_,_⟩ := after
    have pub' : some st ∈ support (publicPrefix b.I b.schema b.choose b.pre pub) := by
      rw [←recordPrefix_forget (publicPrefix b.I b.schema b.choose b.pre pub),support_map]
      exact ⟨_,reached_of_simulateQ _ _ hprep,rfl⟩
    rw [publicPrefix,mem_support_bind_iff] at pub'
    obtain ⟨ck,_,after⟩ := pub'
    cases hreg : register pub ck with
    | none => simp [hreg] at after
    | some registry =>
      simp only [hreg,mem_support_bind_iff,support_pure,Set.mem_singleton_iff,Option.some.injEq] at after
      obtain ⟨x,keySeen,⟨state,issued⟩,issuedSeen,rfl⟩ := after
      exact ⟨x, mem_support_of_mem_support_liftComp MixedPublicReads _ _ keySeen,rfl,rfl,
        RegisteredIssuer.issueStep_domain b.I registry b.schema x
          (b.pre (b.I.pk x) registry.publicKey) [] (by simp) issuedSeen⟩

namespace Deployment
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable {root : BbsEphRequest limbs N L}
variable (d : Deployment root Nonce GT) (ports : PortsFor d)
variable (choose : Parameters → (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : Parameters → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : Parameters → State → Nonce → OracleComp (WalletClient honest) ByteArray)
local notation "sel" => (fun t => d.session t ports p choose pre wallet)

/-- Simultaneous setup and evidence readback, for a single physical table
and every supported replay history. Duplicate-key rejection is retained.
All selected issuance records have the domain obtained from the same
base-address SHA as the credential naming digest and accepted device read. -/
theorem physical_history (keys : Fin honest → EnrollmentSecret) (H : ByteArray → BindingDigest)
    (qIssued : Nat) (budget : ∀ t owners, IsQueryBoundP (pre t owners) (fun q => q.isRight = true) qIssued)
    (z : History sel)
    (seen : z ∈ support (simulateQ (Signing.Table.fixed H) (physical p S T U V root sel keys))) :
    z.1 = atTable root (H ∘ replayAddress 0) ∧
    ∀ e, z.2.1 = some e →
      (∃ x ∈ support d.draw, e.original.issuerKey = (d.issuer z.1).pk x) ∧
      e.original.issuerKey = d.publicAt z.1 ∧ e.original.issuerDomain = z.1.domain ∧
      (∀ row ∈ e.original.issued, row.record.domain = z.1.domain) ∧
      (∀ i, e.original.registry.publicKey (.inl i) = honestPublicKey (keys i)) ∧
      (∀ acc, e.original.accepted = some acc →
        acc.digest = H (replayAddress 0 acc.view.target.message)) ∧
      e.rows.length = passCount p limbs S T U V ∧ e.original.issued.length ≤ qIssued := by
  rw [physical_fixed,support_map] at seen
  obtain ⟨z0,hz,rfl⟩ := seen
  refine ⟨rfl,?_⟩
  intro e he
  let t := atTable root (H ∘ replayAddress 0)
  let b := sel t
  have reached : some e ∈ support (play b p S T U V (honestPublicKey ∘ keys)) := by
    have h := reached_of_simulateQ_run _ _ _ (reached_of_simulateQ _ _ hz)
    exact he ▸ h
  obtain ⟨x,hx,pk,dom,allRows⟩ := play_issuer p S T U V b _ reached
  have facts := registeredReplayClient_fixedFacts b.spec b.I b.v b.parsed b.req b.source b.schema
    b.choose b.pre b.wallet b.encode p S T U V keys H hz he
  exact ⟨⟨x,hx,pk⟩,pk.trans (d.key_public t x), dom,allRows,facts.1,facts.2,
    registeredReplayClient_completed b.spec b.I b.schema b.v b.parsed b.req b.source b.choose
      b.pre b.wallet (fun n => (b.encode n).val) p S T U V _ e reached,
    registeredReplayClient_issuedBudget b.spec b.I b.schema b.v b.parsed b.req b.source b.choose
      b.pre b.wallet (fun n => (b.encode n).val) p S T U V _ qIssued (fun _ => budget t) e reached⟩

/-- No issuer mismatch or recording failure is charged on this joint law.
This includes the actual (possibly empty) successful issuance log and
retains registration and pre-nonce aborts. -/
theorem mismatch_zero
    (qIssued : Nat) (budget : ∀ t owners, IsQueryBoundP (pre t owners) (fun q => q.isRight = true) qIssued) :
    Pr{let z ← experiment p S T U V root sel}[
      ∃ e, z.2.1 = some e ∧
        (e.original.issuerKey ≠ d.publicAt z.1 ∨ e.original.issuerDomain ≠ z.1.domain ∨
          (∃ row ∈ e.original.issued, row.record.domain ≠ z.1.domain) ∨
          e.rows.length ≠ passCount p limbs S T U V ∨ e.original.issued.length > qIssued)] = 0 := by
  apply le_antisymm _ zero_le
  unfold experiment
  apply prEvent_bind_le_of_forall_le
  intro keys
  apply tableRun_le_of_fixed
  intro H
  apply le_of_eq
  apply prEvent_eq_zero_of_forall_mem_support
  rintro z seen ⟨e,he,bad⟩
  obtain ⟨_,pk,dom,allRows,_,_,runs,count⟩ :=
    (physical_history p S T U V d ports choose pre wallet keys H qIssued budget z seen).2 e he
  rcases bad with bad | bad | ⟨_,hm,bad⟩ | bad | bad
  · exact bad pk
  · exact bad dom
  · exact bad (allRows _ hm)
  · exact bad runs
  · exact (not_lt_of_ge count) bad

end Deployment
end JointRegistration
end DeviceBinding.AnonymousEnrollment.Search.Runtime
