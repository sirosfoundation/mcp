-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredIssuerLiveGame

namespace DeviceBinding.AnonymousEnrollment.RegisteredIssuer
open OracleComp OracleSpec Socket SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

variable {L : Nat} {G1 : Type}
variable (I : Issuer BLSScalar G1 L)
local notation "Ports" => (unifSpec + SignSpec BLSScalar G1 L)
local notation "Live" => ((SharedShaXmd.Cache × LocalShakeCache) × List PrefixHashRead)

/-- The game adversary sends logical public SHA addresses to their physical
replay namespace before consulting the actual lazy SHA cache. The read log
continues to record the original logical addresses. -/
noncomputable def recordIssuerLabeledLive (label : ByteArray → ByteArray) :
    QueryImpl (IssuerPorts G1 L) (StateT Live (OracleComp Ports))
  | .inl q => fun st =>
      (fun z => (z.1.1,((z.1.2,z.2),recordPrefixRead q z.1.1 st.2))) <$>
        liftComp (evalMixed (simulateQ (labelMixedPort label) (MixedPublicReads.query q))
          st.1.1 st.1.2) Ports
  | .inr m => StateT.lift ((unifSpec + SignSpec BLSScalar G1 L).query (.inr m))

private theorem labeled_public (label : ByteArray → ByteArray) (k : I.K)
    (q : MixedPublicReads.Domain) (st : Live) (records : List (Fin L → BLSScalar)) :
    (simulateQ (signImpl I k)
      ((recordIssuerLabeledLive (G1 := G1) (L := L) label (.inl q)).run st)).run records =
      (fun z => ((z.1.1,((z.1.2,z.2),recordPrefixRead q z.1.1 st.2)),records)) <$>
        evalMixed (simulateQ (labelMixedPort label) (MixedPublicReads.query q)) st.1.1 st.1.2 := by
  simp only [recordIssuerLabeledLive, StateT.run, StateT.run_map]
  rw [simulateQ_map]
  change (((fun z => (z.1.1,((z.1.2,z.2),recordPrefixRead q z.1.1 st.2))) <$>
    simulateQ (signImpl I k)
      (liftComp (evalMixed (simulateQ (labelMixedPort label) (MixedPublicReads.query q))
        st.1.1 st.1.2) Ports)).run records) = _
  rw [StateT.run_map, signImpl_liftComp]
  simp [Functor.map_map]

/-- Exact labeled adaptive coupling of the BBS game to public reads, both
lazy caches, logical read records and successful signing vectors. -/
theorem recordIssuerLabeledLive_joint {A : Type} (label : ByteArray → ByteArray) (k : I.K)
    (P : OracleComp (IssuerPorts G1 L) A)
    (sha : SharedShaXmd.Cache) (shake : LocalShakeCache)
    (reads : List PrefixHashRead) (records : List (Fin L → BLSScalar)) :
    (fun z => ((((z.1.1,z.2),z.1.2.2),z.1.2.1.1),z.1.2.1.2)) <$>
      (simulateQ (signImpl I k)
        ((simulateQ (recordIssuerLabeledLive (G1 := G1) (L := L) label) P).run
          ((sha,shake),reads))).run records =
      evalMixed (simulateQ (labelMixedPort label)
        (recordPrefixFrom ((simulateQ (issueChallenger I k) P).run records) reads)) sha shake := by
  induction P using OracleComp.inductionOn generalizing sha shake reads records with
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
      rw [rawStep, recordPrefixFrom_query]
      simp only [simulateQ_bind]
      rw [evalMixed_bind]
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      rw [labeled_public I label k pubq ((sha,shake),reads) records]
      simp only [simulateQ_spec_query]
      simp only [bind_map_left, map_bind, Functor.map_map, Function.comp_def]
      apply bind_congr
      rintro ⟨⟨r,nextSha⟩,nextShake⟩
      exact ih r nextSha nextShake (recordPrefixRead pubq r reads) records
    · simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        recordIssuerLabeledLive, StateT.run_lift, issueChallenger, signImpl,
        map_bind, bind_map_left, pure_bind, evalMixed_bind, recordPrefixFrom_bind]
      cases h : I.sign k m with
      | none => exact ih none sha shake reads records
      | some sig => exact ih (some sig) sha shake reads (m :: records)


/-- The actual registered logical issuer prefix is coupled to the BBS game
after every public SHA address has been physically tagged by `label`. -/
theorem publicPrefixForwardRaw_labeledLive_joint
    {honest controlled width limbs : Nat} {State : Type}
    (schema : Schema L width limbs)
    (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
    (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)
    (pub : Fin honest → PublicKey) (k : I.K)
    (label : ByteArray → ByteArray) (sha : SharedShaXmd.Cache) (shake : LocalShakeCache) :
    (fun z => ((((z.1.1,z.2),z.1.2.2),z.1.2.1.1),z.1.2.1.2)) <$>
      (simulateQ (signImpl I k)
        ((simulateQ (recordIssuerLabeledLive (G1 := G1) (L := L) label)
          (publicPrefixForwardRaw I schema choose pre pub (I.pk k))).run
          ((sha,shake),[]))).run [] =
      evalMixed (simulateQ (labelMixedPort label) (recordPrefix (do
        let controlledKeys ← choose pub
        match register pub controlledKeys with
        | none => pure (none,[])
        | some registry => do
          let (state,issued) ← (simulateQ (issueStep I k registry schema)
            (pre (I.pk k) registry.publicKey)).run []
          pure (some ⟨registry,I.pk k,I.dom (I.pk k),state,issued⟩,
            successfulVectors registry schema issued)))) sha shake := by
  have law := recordIssuerLabeledLive_joint I label k
    (publicPrefixForwardRaw I schema choose pre pub (I.pk k)) sha shake [] []
  rw [publicPrefixForwardRaw_joint I schema choose pre pub k] at law
  exact law

private theorem labeledLiftCoins_signFree {A : Type} (P : ProbComp A) :
    IsQueryBoundP (liftComp P (unifSpec + SignSpec BLSScalar G1 L))
      (fun q => q.isRight = true) 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q cont ih =>
    rw [liftComp_bind, liftComp_query, ← Nat.zero_add 0]
    exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 (by simp))
      (fun r _ => ih r)

/-- Labeling public SHA addresses changes no BBS signing query. -/
theorem recordIssuerLabeledLive_signBudget {A : Type} (label : ByteArray → ByteArray)
    (P : OracleComp (IssuerPorts G1 L) A)
    (qSign : Nat) (budget : IsQueryBoundP P (fun q => q.isRight = true) qSign)
    (st : Live) :
    IsQueryBoundP ((simulateQ (recordIssuerLabeledLive (G1 := G1) (L := L) label) P).run st)
      (fun q : (unifSpec + SignSpec BLSScalar G1 L).Domain => q.isRight = true) qSign := by
  refine budget.simulateQ_run_of_step (fun t ht state => ?_) (fun t ht state => ?_) st
  · rcases t with qPub | m
    · simp at ht
    · simp only [recordIssuerLabeledLive, StateT.run_lift]
      have hquery : IsQueryBoundP
          (liftM ((unifSpec + SignSpec BLSScalar G1 L).query (.inr m)) :
            OracleComp (unifSpec + SignSpec BLSScalar G1 L) (Option (G1 × BLSScalar)))
          (fun q : (unifSpec + SignSpec BLSScalar G1 L).Domain => q.isRight = true) 1 :=
        (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
      exact isQueryBoundP_bind (n := 1) (m := 0) hquery
        (fun _ _ => isQueryBoundP_pure _ _ 0)
  · rcases t with qPub | m
    · simp only [recordIssuerLabeledLive, StateT.run]
      rw [isQueryBoundP_map_iff]
      exact labeledLiftCoins_signFree (G1 := G1) (L := L)
        (evalMixed (simulateQ (labelMixedPort label) (MixedPublicReads.query qPub))
          state.1.1 state.1.2)
    · simp at ht

/-- The physically tagged registered BBS adversary stays within `qSign`. -/
theorem publicPrefixLabeledLiveGame_signBudget
    {honest controlled width limbs : Nat} {State : Type}
    (schema : Schema L width limbs)
    (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
    (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)
    (pub : Fin honest → PublicKey) (pk : I.PK) (label : ByteArray → ByteArray) (qSign : Nat)
    (issueCount : ∀ pk owners, IsQueryBoundP (pre pk owners) (fun q => q.isRight = true) qSign)
    (st : Live) :
    IsQueryBoundP ((simulateQ (recordIssuerLabeledLive (G1 := G1) (L := L) label)
      (publicPrefixForwardRaw I schema choose pre pub pk)).run st)
      (fun q : (unifSpec + SignSpec BLSScalar G1 L).Domain => q.isRight = true) qSign := by
  exact recordIssuerLabeledLive_signBudget (G1 := G1) (L := L) label _ qSign
    (publicPrefixForwardRaw_signBudget I schema choose pre pub pk qSign issueCount) st

end DeviceBinding.AnonymousEnrollment.RegisteredIssuer
