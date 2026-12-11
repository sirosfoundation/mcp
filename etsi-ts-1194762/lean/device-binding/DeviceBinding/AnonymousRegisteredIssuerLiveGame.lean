-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredIssuerLiveKeySwap
import DeviceBinding.AnonymousRegisteredIssuerGameBridge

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

/-- The BBS game adversary runs actual lazy SHA and SHAKE public reads with
both caches retained. BBS signing alone is sent to the challenger. -/
noncomputable def recordIssuerLive :
    QueryImpl (IssuerPorts G1 L) (StateT Live (OracleComp Ports))
  | .inl q => fun st =>
      (fun z => (z.1.1,((z.1.2,z.2),recordPrefixRead q z.1.1 st.2))) <$>
        liftComp (evalMixed (MixedPublicReads.query q) st.1.1 st.1.2) Ports
  | .inr m => StateT.lift ((unifSpec + SignSpec BLSScalar G1 L).query (.inr m))

/-- One public read updates exactly the real lazy caches and read logger and
makes no BBS signing query. -/
theorem recordIssuerLive_public (k : I.K) (q : MixedPublicReads.Domain)
    (st : Live) (records : List (Fin L → BLSScalar)) :
    (simulateQ (signImpl I k) ((recordIssuerLive (G1 := G1) (L := L) (.inl q)).run st)).run records =
      (fun z => ((z.1.1,((z.1.2,z.2),recordPrefixRead q z.1.1 st.2)),records)) <$>
        evalMixed (MixedPublicReads.query q) st.1.1 st.1.2 := by
  simp only [recordIssuerLive, StateT.run, StateT.run_map]
  rw [simulateQ_map]
  change (((fun z => (z.1.1,((z.1.2,z.2),recordPrefixRead q z.1.1 st.2))) <$>
    simulateQ (signImpl I k)
      (liftComp (evalMixed (MixedPublicReads.query q) st.1.1 st.1.2)
        (unifSpec + SignSpec BLSScalar G1 L))).run records) = _
  rw [StateT.run_map, signImpl_liftComp]
  simp [Functor.map_map]


/-- The actual BBS signing game jointly reproduces every adaptive public
read, both lazy public caches, and the complete successful signing log. -/
theorem recordIssuerLive_joint {A : Type} (k : I.K)
    (P : OracleComp (IssuerPorts G1 L) A)
    (sha : SharedShaXmd.Cache) (shake : LocalShakeCache)
    (reads : List PrefixHashRead) (records : List (Fin L → BLSScalar)) :
    (fun z => ((((z.1.1,z.2),z.1.2.2),z.1.2.1.1),z.1.2.1.2)) <$>
      (simulateQ (signImpl I k)
        ((simulateQ (recordIssuerLive (G1 := G1) (L := L)) P).run ((sha,shake),reads))).run records =
      evalMixed (recordPrefixFrom ((simulateQ (issueChallenger I k) P).run records) reads) sha shake := by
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
      rw [rawStep, recordPrefixFrom_query, evalMixed_bind]
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      rw [recordIssuerLive_public I k pubq ((sha,shake),reads) records]
      simp only [bind_map_left, map_bind, Functor.map_map, Function.comp_def]
      apply bind_congr
      rintro ⟨⟨r,nextSha⟩,nextShake⟩
      exact ih r nextSha nextShake (recordPrefixRead pubq r reads) records
    · simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        recordIssuerLive, StateT.run_lift, issueChallenger, signImpl,
        map_bind, bind_map_left, pure_bind, evalMixed_bind, recordPrefixFrom_bind]
      cases h : I.sign k m with
      | none => exact ih none sha shake reads records
      | some sig => exact ih (some sig) sha shake reads (m :: records)


private theorem gameLiftCoins_live_signFree {A : Type} (P : ProbComp A) :
    IsQueryBoundP (liftComp P (unifSpec + SignSpec BLSScalar G1 L))
      (fun q => q.isRight = true) 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q cont ih =>
    rw [liftComp_bind, liftComp_query, ← Nat.zero_add 0]
    exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 (by simp))
      (fun r _ => ih r)

/-- The actual public-cache handler makes zero BBS signing queries. The
complete live game adversary inherits the original issuance-call budget. -/
theorem recordIssuerLive_signBudget {A : Type} (P : OracleComp (IssuerPorts G1 L) A)
    (qSign : Nat) (budget : IsQueryBoundP P (fun q => q.isRight = true) qSign)
    (st : Live) :
    IsQueryBoundP ((simulateQ (recordIssuerLive (G1 := G1) (L := L)) P).run st)
      (fun q : (unifSpec + SignSpec BLSScalar G1 L).Domain => q.isRight = true) qSign := by
  refine budget.simulateQ_run_of_step (fun t ht state => ?_) (fun t ht state => ?_) st
  · rcases t with qPub | m
    · simp at ht
    · simp only [recordIssuerLive, StateT.run_lift]
      have hquery : IsQueryBoundP
          (liftM ((unifSpec + SignSpec BLSScalar G1 L).query (.inr m)) :
            OracleComp (unifSpec + SignSpec BLSScalar G1 L) (Option (G1 × BLSScalar)))
          (fun q : (unifSpec + SignSpec BLSScalar G1 L).Domain => q.isRight = true) 1 :=
        (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
      exact isQueryBoundP_bind (n := 1) (m := 0) hquery
        (fun _ _ => isQueryBoundP_pure _ _ 0)
  · rcases t with qPub | m
    · simp only [recordIssuerLive, StateT.run]
      rw [isQueryBoundP_map_iff]
      exact gameLiftCoins_live_signFree (G1 := G1) (L := L)
        (evalMixed (MixedPublicReads.query qPub) state.1.1 state.1.2)
    · simp at ht



/-- The actual registered issuer prefix is a BBS signing-game transcript
under lazy SHA and SHAKE, jointly with both caches and the physical read log. -/
theorem publicPrefixForwardRaw_live_joint
    {honest controlled width limbs : Nat} {State : Type}
    (schema : Schema L width limbs)
    (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
    (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)
    (pub : Fin honest → PublicKey) (k : I.K)
    (sha : SharedShaXmd.Cache) (shake : LocalShakeCache) :
    (fun z => ((((z.1.1,z.2),z.1.2.2),z.1.2.1.1),z.1.2.1.2)) <$>
      (simulateQ (signImpl I k)
        ((simulateQ (recordIssuerLive (G1 := G1) (L := L))
          (publicPrefixForwardRaw I schema choose pre pub (I.pk k))).run
          ((sha,shake),[]))).run [] =
      evalMixed (recordPrefix (do
        let controlledKeys ← choose pub
        match register pub controlledKeys with
        | none => pure (none,[])
        | some registry => do
          let (state,issued) ← (simulateQ (issueStep I k registry schema)
            (pre (I.pk k) registry.publicKey)).run []
          pure (some ⟨registry,I.pk k,I.dom (I.pk k),state,issued⟩,
            successfulVectors registry schema issued))) sha shake := by
  have law := recordIssuerLive_joint I k
    (publicPrefixForwardRaw I schema choose pre pub (I.pk k)) sha shake [] []
  rw [publicPrefixForwardRaw_joint I schema choose pre pub k] at law
  exact law

/-- The registered live BBS adversary has at most the frozen issuance-call
budget, even while SHA and SHAKE remain lazy and adaptive. -/
theorem publicPrefixLiveGame_signBudget
    {honest controlled width limbs : Nat} {State : Type}
    (schema : Schema L width limbs)
    (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
    (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)
    (pub : Fin honest → PublicKey) (pk : I.PK) (qSign : Nat)
    (issueCount : ∀ pk owners, IsQueryBoundP (pre pk owners) (fun q => q.isRight = true) qSign)
    (st : Live) :
    IsQueryBoundP ((simulateQ (recordIssuerLive (G1 := G1) (L := L))
      (publicPrefixForwardRaw I schema choose pre pub pk)).run st)
      (fun q : (unifSpec + SignSpec BLSScalar G1 L).Domain => q.isRight = true) qSign := by
  exact recordIssuerLive_signBudget (G1 := G1) (L := L) _ qSign
    (publicPrefixForwardRaw_signBudget I schema choose pre pub pk qSign issueCount) st

end DeviceBinding.AnonymousEnrollment.RegisteredIssuer
