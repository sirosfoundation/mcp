-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredIssuerRecorded

namespace DeviceBinding.AnonymousEnrollment.RegisteredIssuer
open OracleComp OracleSpec Socket SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon MultiUser
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

variable {L : Nat} {G1 A : Type}
variable (I : Issuer BLSScalar G1 L)
local notation "Ports" => (unifSpec + SignSpec BLSScalar G1 L)

/-- The BBS game adversary answers its public SHA and SHAKE queries from fixed
tables, records each physical prefix read, and forwards BBS signing queries. -/
noncomputable def recordIssuerFixed (sha : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) :
    QueryImpl (IssuerPorts G1 L)
      (StateT (List PrefixHashRead) (OracleComp Ports))
  | .inl q => fun reads => do
      let r ← liftComp (fixedPublic sha shake (MixedPublicReads.query q)) Ports
      pure (r, recordPrefixRead q r reads)
  | .inr m => StateT.lift ((unifSpec + SignSpec BLSScalar G1 L).query (.inr m))

/-- The actual BBS signing oracle and its complete successful-vector log
jointly reproduce the deterministic issuer-key simulation and recorded public
reads, for any adaptive client of the mixed issuer ports. -/
theorem recordIssuerFixed_joint (k : I.K)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp (IssuerPorts G1 L) A)
    (reads : List PrefixHashRead) (records : List (Fin L → BLSScalar)) :
    (fun z => ((z.1.1,z.2),z.1.2)) <$>
      (simulateQ (signImpl I k) ((simulateQ (recordIssuerFixed (G1 := G1) (L := L) sha shake) P).run reads)).run records =
      fixedPublic sha shake
        (recordPrefixFrom ((simulateQ (issueChallenger I k) P).run records) reads) := by
  induction P using OracleComp.inductionOn generalizing reads records with
  | pure a => rfl
  | query_bind q cont ih =>
    rcases q with pubq | m
    · have rawStep :
          (simulateQ (issueChallenger I k)
            (((IssuerPorts G1 L).query (.inl pubq) : OracleComp (IssuerPorts G1 L) _) >>= cont)).run records =
          (MixedPublicReads.query pubq : OracleComp MixedPublicReads _) >>= fun r =>
            (simulateQ (issueChallenger I k) (cont r)).run records := by
        simp [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
          issueChallenger, StateT.run_lift, bind_map_left, map_bind, pure_bind]
      rw [rawStep, recordPrefixFrom_query, fixedPublic_bind]
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
      have one :
          (simulateQ (signImpl I k)
            ((recordIssuerFixed (G1 := G1) (L := L) sha shake (.inl pubq)).run reads)).run records =
          (fun r => ((r,recordPrefixRead pubq r reads),records)) <$>
            fixedPublic sha shake (MixedPublicReads.query pubq) := by
        simp [recordIssuerFixed, signImpl_liftComp, StateT.run]
        rw [← liftComp_eq_liftM]
        change (((fun a => (a,recordPrefixRead pubq a reads)) <$>
          simulateQ (signImpl I k) (liftComp (fixedPublic sha shake (MixedPublicReads.query pubq)) Ports)).run records) = _
        rw [StateT.run_map, signImpl_liftComp]
        simp [Functor.map_map]
      rw [one]
      simp only [bind_map_left, map_bind, Functor.map_map, Function.comp_def]
      apply bind_congr
      intro r
      exact ih r (recordPrefixRead pubq r reads) records
    · simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        recordIssuerFixed, StateT.run_lift, issueChallenger, signImpl,
        map_bind, bind_map_left, pure_bind, fixedPublic_bind, recordPrefixFrom_bind]
      cases h : I.sign k m with
      | none => exact ih none reads records
      | some sig => exact ih (some sig) reads (m :: records)


/-- The actual keyed and recorded issuer prefix is an exact BBS signing-game
transcript: the challenger supplies every admitted signature, while the
adversary simulates the fixed public tables and records every prefix read. -/
theorem publicPrefixKeyed_recorded_signGame_joint
    {honest controlled width limbs : Nat} {State : Type}
    (schema : Schema L width limbs)
    (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
    (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)
    (pub : Fin honest → PublicKey)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    (fun z => (keyedIssueSummary I schema z.1,z.2)) <$>
        fixedPublic sha shake (recordPrefix (publicPrefixKeyed I schema choose pre pub)) =ᵈ
      (do let k ← I.keyGen
          (fun (z : (Option (PublicPrefix schema I.PK G1 State honest controlled) ×
            List PrefixHashRead) × List (Fin L → BLSScalar)) =>
              ((z.1.1.map (fun ctx => (k,ctx)),z.2),z.1.2)) <$>
            (simulateQ (signImpl I k)
              ((simulateQ (recordIssuerFixed (G1 := G1) (L := L) sha shake)
                (publicPrefixForwardRaw I schema choose pre pub (I.pk k))).run [])).run []) := by
  have joint := publicPrefixKeyed_recorded_challenger_joint I schema choose pre pub sha shake
  apply joint.trans
  apply _root_.EvalDistEq.bind_right
  intro k
  have bridge := recordIssuerFixed_joint I k sha shake
    (publicPrefixForwardRaw I schema choose pre pub (I.pk k)) [] []
  have mapped := congrArg (fun P => (fun z =>
      ((z.1.1.map (fun ctx => (k,ctx)),z.1.2),z.2)) <$> P) bridge
  simp only [Functor.map_map, Function.comp_def, recordPrefix] at mapped
  rw [mapped]
  exact EvalDistEq.rfl


private theorem gameLiftCoins_signFree {B : Type} (P : ProbComp B) :
    IsQueryBoundP (liftComp P Ports) (fun q => q.isRight = true) 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q cont ih =>
    rw [liftComp_bind, liftComp_query, ← Nat.zero_add 0]
    exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 (by simp))
      (fun r _ => ih r)

/-- Read recording and local public hash simulation add no BBS signing query;
every BBS query comes from the original mixed issuer client. -/
theorem recordIssuerFixed_signBudget (sha : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (P : OracleComp (IssuerPorts G1 L) A)
    (qSign : Nat) (budget : IsQueryBoundP P (fun q => q.isRight = true) qSign)
    (reads : List PrefixHashRead) :
    IsQueryBoundP ((simulateQ (recordIssuerFixed (G1 := G1) (L := L) sha shake) P).run reads)
      (fun q : (unifSpec + SignSpec BLSScalar G1 L).Domain => q.isRight = true) qSign := by
  refine budget.simulateQ_run_of_step (fun t ht st => ?_) (fun t ht st => ?_) reads
  · rcases t with qPub | m
    · simp at ht
    · simp only [recordIssuerFixed, StateT.run_lift]
      have hquery : IsQueryBoundP
          (liftM ((unifSpec + SignSpec BLSScalar G1 L).query (.inr m)) : OracleComp Ports (Option (G1 × BLSScalar)))
          (fun q : (unifSpec + SignSpec BLSScalar G1 L).Domain => q.isRight = true) 1 :=
        (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
      exact isQueryBoundP_bind (n := 1) (m := 0) hquery
        (fun _ _ => isQueryBoundP_pure _ _ 0)
  · rcases t with qPub | m
    · simp only [recordIssuerFixed, StateT.run]
      have h := gameLiftCoins_signFree (G1 := G1) (L := L)
        (fixedPublic sha shake (MixedPublicReads.query qPub))
      exact isQueryBoundP_bind (n := 0) (m := 0) h
        (fun _ _ => isQueryBoundP_pure _ _ 0)
    · simp at ht




private theorem issueForward_signBudget
    {honest controlled width limbs : Nat} (schema : Schema L width limbs)
    (registry : Registry honest controlled) (pk : I.PK)
    (P : OracleComp (IssueClient honest controlled L G1) A)
    (qSign : Nat) (budget : IsQueryBoundP P (fun q => q.isRight = true) qSign)
    (records : List (Issuance registry schema)) :
    IsQueryBoundP ((simulateQ (issueForward I registry schema pk) P).run records)
      (fun q : (IssuerPorts G1 L).Domain => q.isRight = true) qSign := by
  refine budget.simulateQ_run_of_step (fun t ht st => ?_) (fun t ht st => ?_) records
  · rcases t with qPub | ⟨owner,m⟩
    · simp at ht
    · simp only [issueForward]
      cases allowed : admit registry schema (I.dom pk) owner m with
      | none => exact isQueryBoundP_pure _ _ 1
      | some row =>
        simp only [allowed, StateT.run_bind]
        refine isQueryBoundP_bind (n := 1) (m := 0) ?_ (fun pair _ => ?_)
        · simp only [StateT.run_lift]
          have hquery : IsQueryBoundP
              (liftM ((IssuerPorts G1 L).query (.inr row.record.messages)) :
                OracleComp (IssuerPorts G1 L) (Option (G1 × BLSScalar)))
              (fun q : (IssuerPorts G1 L).Domain => q.isRight = true) 1 :=
            (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
          exact isQueryBoundP_bind (n := 1) (m := 0) hquery
            (fun _ _ => isQueryBoundP_pure _ _ 0)
        · rcases pair with ⟨reply,nextState⟩
          cases reply <;> simp [StateT.run_pure, StateT.run_modify]
  · rcases t with qPub | ⟨owner,m⟩
    · simp only [issueForward, StateT.run_lift]
      have hquery : IsQueryBoundP
          (liftM ((IssuerPorts G1 L).query (.inl qPub)) : OracleComp (IssuerPorts G1 L) _)
          (fun q : (IssuerPorts G1 L).Domain => q.isRight = true) 0 :=
        (isQueryBoundP_query_iff _ _ 0).2 (by simp)
      exact isQueryBoundP_bind (n := 0) (m := 0) hquery
        (fun _ _ => isQueryBoundP_pure _ _ 0)
    · simp at ht


private theorem publicChoice_signFree {B : Type}
    (P : OracleComp MixedPublicReads B) :
    IsQueryBoundP (simulateQ (fun q => ((IssuerPorts G1 L).query (.inl q) :
      OracleComp (IssuerPorts G1 L) (MixedPublicReads.Range q))) P)
      (fun q : (IssuerPorts G1 L).Domain => q.isRight = true) 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q cont ih =>
    rw [simulateQ_bind, simulateQ_spec_query, ← Nat.zero_add 0]
    exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 (by simp))
      (fun r _ => ih r)

/-- The raw recorded BBS challenger prefix makes no more signing queries
than the pre-nonce issuance client makes issue calls. -/
theorem publicPrefixForwardRaw_signBudget
    {honest controlled width limbs : Nat} {State : Type}
    (schema : Schema L width limbs)
    (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
    (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)
    (pub : Fin honest → PublicKey) (pk : I.PK) (qSign : Nat)
    (issueCount : ∀ pk owners, IsQueryBoundP (pre pk owners) (fun q => q.isRight = true) qSign) :
    IsQueryBoundP (publicPrefixForwardRaw I schema choose pre pub pk)
      (fun q : (IssuerPorts G1 L).Domain => q.isRight = true) qSign := by
  have h0 := publicChoice_signFree (G1 := G1) (L := L) (choose pub)
  have h : IsQueryBoundP (publicPrefixForwardRaw I schema choose pre pub pk)
      (fun q : (IssuerPorts G1 L).Domain => q.isRight = true) (0 + qSign) := by
    unfold publicPrefixForwardRaw
    refine isQueryBoundP_bind h0 (fun controlledKeys _ => ?_)
    cases hr : register pub controlledKeys with
    | none => simp [hr]
    | some registry =>
      simp only [hr]
      exact isQueryBoundP_bind (n := qSign) (m := 0)
        (issueForward_signBudget I schema registry pk
          (pre pk registry.publicKey) qSign (issueCount pk registry.publicKey) [])
        (fun _ _ => isQueryBoundP_pure _ _ 0)
  simpa only [Nat.zero_add] using h

/-- The fully recorded BBS game adversary obeys the frozen signing-call budget. -/
theorem publicPrefixRecordedGame_signBudget
    {honest controlled width limbs : Nat} {State : Type}
    (schema : Schema L width limbs)
    (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
    (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)
    (pub : Fin honest → PublicKey) (pk : I.PK)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (qSign : Nat)
    (issueCount : ∀ pk owners, IsQueryBoundP (pre pk owners) (fun q => q.isRight = true) qSign) :
    IsQueryBoundP ((simulateQ (recordIssuerFixed (G1 := G1) (L := L) sha shake)
      (publicPrefixForwardRaw I schema choose pre pub pk)).run [])
      (fun q : (unifSpec + SignSpec BLSScalar G1 L).Domain => q.isRight = true) qSign := by
  exact recordIssuerFixed_signBudget (G1 := G1) (L := L) sha shake _ qSign
    (publicPrefixForwardRaw_signBudget I schema choose pre pub pk qSign issueCount) []

end DeviceBinding.AnonymousEnrollment.RegisteredIssuer
