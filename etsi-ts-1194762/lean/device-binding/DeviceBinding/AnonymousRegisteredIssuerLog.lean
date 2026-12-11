-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousEnrollmentAccountability
import DeviceBinding.AnonymousProducerPreparation

/-! The anonymous issuance port forwards the full scalar vector and logs only
successful replies. The issuer-game signing history is exactly the projection
of the retained anonymous issuance records. -/
namespace DeviceBinding.AnonymousEnrollment.RegisteredIssuer
open OracleComp OracleSpec Socket SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon MultiUser

set_option linter.unusedSimpArgs false

variable {honest controlled L width limbs : Nat} {G1 A : Type}
variable [AddCommGroup G1] [Module BLSScalar G1]

abbrev IssuerPorts (G1 : Type) (L : Nat) := MixedPublicReads + SignSpec BLSScalar G1 L

variable (I : Issuer BLSScalar G1 L)
variable (registry : Registry honest controlled) (schema : Schema L width limbs)

def issueForward (pk : I.PK) :
    QueryImpl (IssueClient honest controlled L G1)
      (StateT (List (Issuance registry schema)) (OracleComp (IssuerPorts G1 L)))
  | .inl q => StateT.lift ((IssuerPorts G1 L).query (.inl q))
  | .inr (owner,messages) =>
    match admit registry schema (I.dom pk) owner messages with
    | none => pure none
    | some row => do
      let reply ← StateT.lift ((IssuerPorts G1 L).query (.inr row.record.messages))
      match reply with
      | none => pure none
      | some sig =>
        modify (row :: ·)
        pure (some sig)

def successfulVectors (records : List (Issuance registry schema)) : List (Fin L → BLSScalar) :=
  records.map fun row => row.record.messages

def issueChallenger (k : I.K) :
    QueryImpl (IssuerPorts G1 L)
      (StateT (List (Fin L → BLSScalar)) (OracleComp MixedPublicReads))
  | .inl q => StateT.lift (MixedPublicReads.query q)
  | .inr m =>
    match I.sign k m with
    | none => pure none
    | some sig => do
      modify (m :: ·)
      pure (some sig)

omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- Exact equality keeps every reply, all public reads and the full successful
vector list in order. Even repeated vectors and signer refusals agree. -/
theorem issueForward_joint (k : I.K) (P : OracleComp (IssueClient honest controlled L G1) A)
    (records : List (Issuance registry schema)) :
    (simulateQ (issueChallenger I k) ((simulateQ (issueForward I registry schema (I.pk k)) P).run records)).run
        (successfulVectors registry schema records) =
      (fun z => (z,successfulVectors registry schema z.2)) <$>
        (simulateQ (issueStep I k registry schema) P).run records := by
  induction P using OracleComp.inductionOn generalizing records with
  | pure a => rfl
  | query_bind q cont ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind] at *
    rcases q with q | ⟨owner,m⟩
    · simp only [issueForward, issueChallenger, issueStep, StateT.run_lift, simulateQ_bind,
        simulateQ_spec_query, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind]
      exact bind_congr fun r => ih r records
    · simp only [issueForward, issueStep]
      cases allowed : admit registry schema (I.dom (I.pk k)) owner m with
      | none =>
        simp only [StateT.run_pure, simulateQ_bind, simulateQ_pure, pure_bind]
        exact ih none records
      | some row =>
        simp only [StateT.run_bind, StateT.run_lift, simulateQ_bind, simulateQ_spec_query]
        cases reply : I.sign k row.record.messages with
        | none =>
          simp only [issueChallenger, reply, StateT.run_pure, pure_bind, simulateQ_bind, simulateQ_pure]
          exact ih none records
        | some sig =>
          simp only [issueChallenger, reply, StateT.run_bind, StateT.run_modify, StateT.run_pure,
            simulateQ_bind, simulateQ_pure, pure_bind]
          exact ih (some sig) (row :: records)

omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- Every newly retained record is at the issuer's configured domain. -/
theorem issueStep_domain (k : I.K) (P : OracleComp (IssueClient honest controlled L G1) A)
    (records : List (Issuance registry schema))
    (domains : ∀ row ∈ records, row.record.domain = I.dom (I.pk k))
    {z : A × List (Issuance registry schema)}
    (seen : z ∈ support ((simulateQ (issueStep I k registry schema) P).run records)) :
    ∀ row ∈ z.2, row.record.domain = I.dom (I.pk k) := by
  induction P using OracleComp.inductionOn generalizing records with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at seen
    subst z
    exact domains
  | query_bind q cont ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at seen
    rcases q with q | ⟨owner,m⟩
    · simp only [issueStep, StateT.run_lift, bind_assoc, pure_bind, mem_support_bind_iff] at seen
      obtain ⟨r,_,reach⟩ := seen
      exact ih r records domains reach
    · simp only [issueStep] at seen
      cases allowed : admit registry schema (I.dom (I.pk k)) owner m with
      | none =>
        simp only [allowed, StateT.run_pure, pure_bind] at seen
        exact ih none records domains seen
      | some row =>
        rw [allowed] at seen
        cases reply : I.sign k row.record.messages with
        | none =>
          simp only [reply, StateT.run_pure, pure_bind] at seen
          exact ih none records domains seen
        | some sig =>
          simp only [reply, StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind] at seen
          apply ih (some sig) (row :: records) _ seen
          intro r hr
          rcases List.mem_cons.mp hr with rfl | prior
          · exact (admit_exact allowed).2.1
          · exact domains r prior

theorem unissuedCore_socket
    {original : Original schema I.PK ByteArray G1 honest controlled}
    {acc : RetainedAcceptance G1 L limbs} {m : Fin L → BLSScalar} {A : G1} {e : BLSScalar}
    (sg : SigGens G1 L) (k : I.K)
    (domain : original.issuerDomain = I.dom (I.pk k))
    (domains : ∀ row ∈ original.issued, row.record.domain = original.issuerDomain)
    (forge : UnissuedCoreForgery sg (I.sk k) original acc m A e) :
    SigEq sg (I.dom (I.pk k)) (I.sk k) m A e ∧
      m ∉ successfulVectors original.registry schema original.issued := by
  obtain ⟨_,accDomain,valid,fresh⟩ := forge
  refine ⟨(accDomain.trans domain) ▸ valid, ?_⟩
  intro mem
  obtain ⟨row,issued,eq⟩ := List.mem_map.mp mem
  exact fresh ⟨row,issued,(domains row issued).trans accDomain.symm,eq⟩

end DeviceBinding.AnonymousEnrollment.RegisteredIssuer
