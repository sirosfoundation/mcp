-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredIssuerLog
import DeviceBinding.AnonymousCollision

/-! Forward admitted issuance to the ordinary BBS signing challenger while
simulating both public hash ports at fixed tables. The successful signing log
remains exactly the projection of the retained anonymous issuance records. -/
namespace DeviceBinding.AnonymousEnrollment.RegisteredIssuer
open OracleComp OracleSpec Socket SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

variable {honest controlled L width limbs : Nat} {G1 A : Type}
variable [AddCommGroup G1] [Module BLSScalar G1]
variable (I : Issuer BLSScalar G1 L)
variable (registry : Registry honest controlled) (schema : Schema L width limbs)
local notation "Ports" => (unifSpec + SignSpec BLSScalar G1 L)

/-- Public SHA and SHAKE reads are locally simulated; only admitted issuance
requests go to the BBS signing challenger. -/
noncomputable def issueForwardFixed (pk : I.PK)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    QueryImpl (IssueClient honest controlled L G1)
      (StateT (List (Issuance registry schema)) (OracleComp Ports))
  | .inl q => StateT.lift (liftComp (fixedPublic sha shake (MixedPublicReads.query q)) Ports)
  | .inr (owner,messages) =>
    match admit registry schema (I.dom pk) owner messages with
    | none => pure none
    | some row => do
      let reply ← StateT.lift ((unifSpec + SignSpec BLSScalar G1 L).query (.inr row.record.messages))
      match reply with
      | none => pure none
      | some sig =>
        modify (row :: ·)
        pure (some sig)

omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- At fixed public tables, the issuer-game challenger records precisely the
successful vectors of the actual anonymous issuance prefix, including
repeated vectors and refusals. -/
theorem issueForwardFixed_joint (k : I.K) (P : OracleComp (IssueClient honest controlled L G1) A)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (records : List (Issuance registry schema)) :
    (simulateQ (signImpl I k) ((simulateQ (issueForwardFixed I registry schema (I.pk k) sha shake) P).run records)).run
        (successfulVectors registry schema records) =
      (fun z => (z,successfulVectors registry schema z.2)) <$>
        fixedPublic sha shake ((simulateQ (issueStep I k registry schema) P).run records) := by
  induction P using OracleComp.inductionOn generalizing records with
  | pure a => rfl
  | query_bind q cont ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind] at *
    rcases q with q | ⟨owner,m⟩
    · simp only [issueForwardFixed, issueStep, StateT.run_lift, simulateQ_bind,
        simulateQ_spec_query, StateT.run_bind, StateT.run_pure, bind_assoc, pure_bind,
        fixedPublic_bind]
      simp only [signImpl_liftComp, bind_map_left, map_bind, simulateQ_pure,
        StateT.run_pure, bind_assoc, pure_bind]
      exact bind_congr fun r => ih r records
    · simp only [issueForwardFixed, issueStep]
      cases allowed : admit registry schema (I.dom (I.pk k)) owner m with
      | none =>
        simp only [StateT.run_pure, simulateQ_bind, simulateQ_pure, pure_bind]
        exact ih none records
      | some row =>
        simp only [StateT.run_bind, StateT.run_lift, simulateQ_bind, simulateQ_spec_query]
        cases reply : I.sign k row.record.messages with
        | none =>
          simp only [signImpl, reply, StateT.run_pure, pure_bind, simulateQ_bind, simulateQ_pure]
          exact ih none records
        | some sig =>
          simp only [signImpl, reply, StateT.run_bind, StateT.run_modify, StateT.run_pure,
            simulateQ_bind, simulateQ_pure, pure_bind]
          exact ih (some sig) (row :: records)

omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- Local random coins used by the fixed public tables do not call the BBS
signing oracle. -/
private theorem liftPublic_signFree {B : Type} (P : ProbComp B) :
    IsQueryBoundP (liftComp P Ports) (fun q => q.isRight = true) 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q cont ih =>
    rw [liftComp_bind, liftComp_query, ← Nat.zero_add 0]
    exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 (by simp)) (fun r _ => ih r)

omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- The fixed-world adversary forwards no more BBS signing queries than the
pre-nonce issuance client itself makes. -/
theorem issueForwardFixed_signBudget (pk : I.PK)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp (IssueClient honest controlled L G1) A) (qSign : Nat)
    (budget : IsQueryBoundP P (fun t => t.isRight = true) qSign)
    (records : List (Issuance registry schema)) :
    IsQueryBoundP ((simulateQ (issueForwardFixed I registry schema pk sha shake) P).run records)
      (fun t => t.isRight = true) qSign := by
  refine budget.simulateQ_run_of_step (fun t ht st => ?_) (fun t ht st => ?_) records
  · rcases t with qPub | ⟨owner,m⟩
    · simp at ht
    · simp only [issueForwardFixed]
      cases allowed : admit registry schema (I.dom pk) owner m with
      | none => exact isQueryBoundP_pure _ _ 1
      | some row =>
        simp only [allowed, StateT.run_bind]
        refine isQueryBoundP_bind (n := 1) (m := 0) ?_ (fun pair _ => ?_)
        · simp only [StateT.run_lift]
          have hquery : IsQueryBoundP
              (liftM ((unifSpec + SignSpec BLSScalar G1 L).query (.inr row.record.messages)) :
                OracleComp (unifSpec + SignSpec BLSScalar G1 L) (Option (G1 × BLSScalar)))
              (fun t : (unifSpec + SignSpec BLSScalar G1 L).Domain => t.isRight = true) 1 :=
            (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
          exact isQueryBoundP_bind (n := 1) (m := 0) hquery
            (fun _ _ => isQueryBoundP_pure _ _ 0)
        · rcases pair with ⟨reply,st'⟩
          cases reply <;> simp [StateT.run_pure, StateT.run_modify]
  · rcases t with qPub | ⟨owner,m⟩
    · simp only [issueForwardFixed, StateT.run_lift]
      have h := liftPublic_signFree (G1 := G1) (L := L)
        (fixedPublic sha shake (MixedPublicReads.query qPub))
      exact isQueryBoundP_bind (n := 0) (m := 0) h
        (fun _ _ => isQueryBoundP_pure _ _ 0)
    · simp at ht
end DeviceBinding.AnonymousEnrollment.RegisteredIssuer

namespace DeviceBinding.AnonymousEnrollment.RegisteredIssuer
open OracleComp OracleSpec Socket SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon MultiUser
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

variable {honest controlled L width limbs : Nat} {G1 State : Type}
variable [AddCommGroup G1] [Module BLSScalar G1]
variable (I : Issuer BLSScalar G1 L) (schema : Schema L width limbs)
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)
local notation "Ports" => (unifSpec + SignSpec BLSScalar G1 L)

/-- The actual public registration/issuance prefix, supplied with the BBS
challenger's public key and locally fixed public hash tables. -/
noncomputable def publicPrefixForward (pub : Fin honest → PublicKey)
    (pk : I.PK) (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    OracleComp Ports (Option (PublicPrefix schema I.PK G1 State honest controlled)) := do
  let controlledKeys ← liftComp (fixedPublic sha shake (choose pub)) Ports
  match register pub controlledKeys with
  | none => pure none
  | some registry =>
    let (state,issued) ← (simulateQ (issueForwardFixed I registry schema pk sha shake)
      (pre pk registry.publicKey)).run []
    pure (some ⟨registry,pk,I.dom pk,state,issued⟩)

omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- Running the forwarded public prefix against key `k` has the same output
and successful-vector log as the original fixed-table registration and
issuance with `k`. This is the T4/T5 game-world identity before nonce/replay. -/
theorem publicPrefixForward_joint (pub : Fin honest → PublicKey) (k : I.K)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    (simulateQ (signImpl I k) (publicPrefixForward I schema choose pre pub (I.pk k) sha shake)).run [] =
      (do let controlledKeys ← fixedPublic sha shake (choose pub)
          match register pub controlledKeys with
          | none => pure (none, [])
          | some registry => do
            let (state,issued) ← fixedPublic sha shake ((simulateQ (issueStep I k registry schema)
              (pre (I.pk k) registry.publicKey)).run [])
            pure (some ⟨registry,I.pk k,I.dom (I.pk k),state,issued⟩,
              successfulVectors registry schema issued)) := by
  unfold publicPrefixForward
  simp only [simulateQ_bind, StateT.run_bind, signImpl_liftComp, bind_map_left,
    map_bind, pure_bind]
  apply bind_congr
  intro controlledKeys
  cases h : register pub controlledKeys with
  | none =>
    simp [h]
  | some registry =>
    simp only [h, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
      map_bind, bind_map_left, pure_bind]
    have joint := issueForwardFixed_joint I registry schema k
      (pre (I.pk k) registry.publicKey) sha shake []
    simp only [successfulVectors, List.map_nil] at joint
    rw [joint]
    simp [successfulVectors, bind_map_left, map_bind, pure_bind]

omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- The complete forwarded public prefix makes at most `qSign` BBS signing
queries when the pre-nonce issuance client makes at most `qSign` issue calls.
Registration and the fixed public hash tables make no signing calls. -/
theorem publicPrefixForward_signBudget (pub : Fin honest → PublicKey)
    (pk : I.PK) (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (qSign : Nat)
    (issueCount : ∀ pk owners, IsQueryBoundP (pre pk owners) (fun q => q.isRight = true) qSign) :
    IsQueryBoundP (publicPrefixForward I schema choose pre pub pk sha shake)
      (fun q => q.isRight = true) qSign := by
  have h0 := liftPublic_signFree (G1 := G1) (L := L) (fixedPublic sha shake (choose pub))
  have h : IsQueryBoundP (publicPrefixForward I schema choose pre pub pk sha shake)
      (fun q => q.isRight = true) (0 + qSign) := by
    unfold publicPrefixForward
    refine isQueryBoundP_bind h0 (fun controlledKeys _ => ?_)
    cases hr : register pub controlledKeys with
    | none => simp [hr]
    | some registry =>
      simp only [hr]
      exact isQueryBoundP_bind (n := qSign) (m := 0)
        (issueForwardFixed_signBudget I registry schema pk sha shake
          (pre pk registry.publicKey) qSign (issueCount pk registry.publicKey) [])
        (fun _ _ => isQueryBoundP_pure _ _ 0)
  simpa only [Nat.zero_add] using h

end DeviceBinding.AnonymousEnrollment.RegisteredIssuer
