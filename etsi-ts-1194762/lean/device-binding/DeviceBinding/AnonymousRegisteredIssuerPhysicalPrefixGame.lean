-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredIssuerLabeledLiveGame
import DeviceBinding.AnonymousRegisteredEvidenceKeyed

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
local notation "KCaptured" => Option ((I.K × Ctx) × Nonce) × List PrefixHashRead
local notation "GamePrefix" => ((Option Ctx × ((SharedShaXmd.Cache × LocalShakeCache) × List PrefixHashRead)) × List (Fin L → BLSScalar))

/-- The native keyed setup is precisely its logical recorded setup run through
physical Base SHA labels and the two genuine lazy public caches. The P256
signing log is empty because the prefix contains no wallet signing calls. -/
theorem registeredSearchSetupRawKeyed_labeled_eval (keys : Fin honest → EnrollmentSecret) :
    runPublic (registeredSearchSetupRawKeyed base I schema choose pre (Nonce := Nonce) keys)
      (fun _ => none) =
    (fun z => (((z.1.1,z.2), (fun _ => [] : Logs honest)),z.1.2)) <$>
      evalMixed (simulateQ (labelMixedPort (replayAddress 0))
        (registeredSetupKeyedRecorded base I schema choose pre (Nonce := Nonce)
          (honestPublicKey ∘ keys))) (fun _ => none) (fun _ => none) := by
  let unwind : (((KCaptured × Logs honest) × SharedShaXmd.Cache) × LocalShakeCache) →
      (((KCaptured × LocalShakeCache) × Logs honest) × SharedShaXmd.Cache) :=
    fun t => (((t.1.1.1,t.2),t.1.1.2),t.1.2)
  have law := translatedMixed_live (honest := honest) (replayAddress 0) keys
    (registeredSetupKeyedRecorded base I schema choose pre (Nonce := Nonce)
      (honestPublicKey ∘ keys)) (fun _ => []) (fun _ => none) (fun _ => none)
  have mapped := congrArg (fun P => unwind <$> P) law
  simpa [unwind, registeredSearchSetupRawKeyed, registeredPrefixPortsKeyedRecorded,
    MultiUser.run, Functor.map_map, Function.comp_def, Prod.mk.eta] using mapped


private theorem labelMixedPort_coins {A : Type} (label : ByteArray → ByteArray)
    (P : ProbComp A) :
    simulateQ (labelMixedPort label) (liftComp P MixedPublicReads) =
      liftComp P MixedPublicReads := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q cont ih =>
    simp only [liftComp_bind]
    change simulateQ _ ((MixedPublicReads.query (.inl (.inl q)) : OracleComp MixedPublicReads _) >>= _) =
      (MixedPublicReads.query (.inl (.inl q)) : OracleComp MixedPublicReads _) >>= _
    rw [simulateQ_bind, simulateQ_spec_query]
    exact bind_congr fun a => ih a

/-- Independent issuer-key coins commute with the physical Base-address
translation while both genuine lazy public caches are retained. -/
theorem evalMixed_labeled_independent_key_swap {A B K : Type}
    (label : ByteArray → ByteArray)
    (P : OracleComp MixedPublicReads A) (coins : ProbComp K)
    (next : A → K → OracleComp MixedPublicReads B)
    (sha : SharedShaXmd.Cache) (shake : LocalShakeCache) :
    evalMixed (simulateQ (labelMixedPort label)
      (P >>= fun a => liftComp coins MixedPublicReads >>= fun k => next a k)) sha shake =ᵈ
    evalMixed (simulateQ (labelMixedPort label)
      (liftComp coins MixedPublicReads >>= fun k => P >>= fun a => next a k)) sha shake := by
  simp only [simulateQ_bind, labelMixedPort_coins]
  exact evalMixed_independent_key_swap (simulateQ (labelMixedPort label) P) coins
    (fun a k => simulateQ (labelMixedPort label) (next a k)) sha shake


private theorem evalMixed_liftCoins_here {A : Type} (P : ProbComp A)
    (sha : SharedShaXmd.Cache) (shake : LocalShakeCache) :
    evalMixed (liftComp P MixedPublicReads) sha shake =
      (fun a => ((a,sha),shake)) <$> P := by
  have liftRaw : Signing.ReplayAuxiliary.embed (Aux := ShakePort) (liftComp P Raw) =
      liftComp P MixedPublicReads := by
    induction P using OracleComp.inductionOn with
    | pure _ => rfl
    | query_bind q cont ih =>
      simp only [liftComp_bind]
      change Signing.ReplayAuxiliary.embed (Aux := ShakePort)
        ((Raw.query (.inl q) : OracleComp Raw _) >>= _) =
          (MixedPublicReads.query (.inl (.inl q)) : OracleComp MixedPublicReads _) >>= _
      simp only [Signing.ReplayAuxiliary.embed, simulateQ_bind, simulateQ_spec_query] at ih ⊢
      exact bind_congr fun a => ih a
  rw [← liftRaw, evalMixed_raw, rawRun_coins, Functor.map_map]

/-- Drawing the otherwise unused issuer key on registration abort remains
invisible after physical SHA address labeling, including both cache states. -/
theorem registeredSetupKeyed_labeled_delayed (pub : Fin honest → PublicKey)
    (label : ByteArray → ByteArray) (sha : SharedShaXmd.Cache) (shake : LocalShakeCache) :
    evalMixed (simulateQ (labelMixedPort label)
      (registeredSetupKeyedRecorded base I schema choose pre (Nonce := Nonce) pub)) sha shake =ᵈ
    evalMixed (simulateQ (labelMixedPort label)
      (registeredSetupKeyedDelayed base I schema choose pre (Nonce := Nonce) pub)) sha shake := by
  rw [registeredSetupKeyedRecorded_split]
  unfold registeredSetupKeyedDelayed
  simp only [simulateQ_bind, evalMixed_bind]
  apply OracleComp.EvalDistEq.bind_congr_of_support
  rintro ⟨⟨⟨controlledKeys,reads⟩,afterSHA⟩,afterShake⟩ _
  cases h : register pub controlledKeys with
  | none =>
    simp only [h, simulateQ_pure, simulateQ_bind, labelMixedPort_coins,
      evalMixed_liftCoins_here, evalMixed_bind, bind_map_left]
    simpa only [evalMixed, simulateQ_pure, StateT.run_pure] using
      (OracleComp.EvalDistEq.bind_const I.keyGen
        (pure (((none,reads),afterSHA),afterShake) : ProbComp _)).symm
  | some registry =>
    simp only [h, simulateQ_bind, labelMixedPort_coins, evalMixed_bind,
      evalMixed_liftCoins_here, bind_map_left]
    exact EvalDistEq.rfl

/-- The actual keyed prefix can draw the BBS game key first while preserving
physical SHA cache, local SHAKE cache, logical reads and nonce-bearing output. -/
theorem registeredSetupKeyed_labeled_reorder (pub : Fin honest → PublicKey)
    (label : ByteArray → ByteArray) (sha : SharedShaXmd.Cache) (shake : LocalShakeCache) :
    evalMixed (simulateQ (labelMixedPort label)
      (registeredSetupKeyedRecorded base I schema choose pre (Nonce := Nonce) pub)) sha shake =ᵈ
    evalMixed (simulateQ (labelMixedPort label)
      (registeredSetupKeyedEarly base I schema choose pre (Nonce := Nonce) pub)) sha shake := by
  apply (registeredSetupKeyed_labeled_delayed base I schema choose pre pub label sha shake).trans
  let tail : ((Fin controlled → PublicKey) × List PrefixHashRead) → I.K →
      OracleComp MixedPublicReads KCaptured := fun z k =>
    match register pub z.1 with
    | none => pure (none,z.2)
    | some registry => do
      let ((state,issued),later) ← recordPrefixFrom
        ((simulateQ (issueStep I k registry schema)
          (pre (I.pk k) registry.publicKey)).run []) z.2
      let nonce ← liftComp ($ᵗ Nonce) MixedPublicReads
      pure (some ((k, ⟨registry,I.pk k,I.dom (I.pk k),state,issued⟩),nonce),later)
  change evalMixed (simulateQ (labelMixedPort label)
      (recordPrefix (choose pub) >>= fun z =>
        liftComp I.keyGen MixedPublicReads >>= fun k => tail z k)) sha shake =ᵈ
    evalMixed (simulateQ (labelMixedPort label)
      (liftComp I.keyGen MixedPublicReads >>= fun k =>
        recordPrefix (choose pub) >>= fun z => tail z k)) sha shake
  exact evalMixed_labeled_independent_key_swap label (recordPrefix (choose pub)) I.keyGen tail sha shake


/-- The deterministic issuer body whose live signing-game transcript is
supplied by the labeled adapter. -/
noncomputable def registeredIssuerBody (pub : Fin honest → PublicKey) (k : I.K) :
    OracleComp MixedPublicReads (Option Ctx × List (Fin L → BLSScalar)) := do
  let controlledKeys ← choose pub
  match register pub controlledKeys with
  | none => pure (none,[])
  | some registry => do
    let (state,issued) ← (simulateQ (issueStep I k registry schema)
      (pre (I.pk k) registry.publicKey)).run []
    pure (some ⟨registry,I.pk k,I.dom (I.pk k),state,issued⟩,
      RegisteredIssuer.successfulVectors registry schema issued)

/-- The early-key setup is the same recorded issuer body followed by one
independent nonce draw on successful registration. -/
theorem registeredSetupKeyedEarly_body (pub : Fin honest → PublicKey) :
    registeredSetupKeyedEarly base I schema choose pre (Nonce := Nonce) pub =
      (do let k ← liftComp I.keyGen MixedPublicReads
          let ((prepared,_history),reads) ← recordPrefix
            (registeredIssuerBody base I schema choose pre pub k)
          match prepared with
          | none => pure (none,reads)
          | some ctx => do
            let nonce ← liftComp ($ᵗ Nonce) MixedPublicReads
            pure (some ((k,ctx),nonce),reads)) := by
  unfold registeredSetupKeyedEarly registeredIssuerBody
  apply bind_congr
  intro k
  simp only [recordPrefix, recordPrefixFrom_bind, bind_assoc]
  apply bind_congr
  rintro ⟨controlledKeys,reads⟩
  cases h : register pub controlledKeys with
  | none => simp [h, recordPrefixFrom]
  | some registry =>
    simp only [h, recordPrefixFrom_bind, bind_assoc]
    apply bind_congr
    rintro ⟨⟨state,issued⟩,later⟩
    simp [recordPrefixFrom]


/-- The nonce-bearing early-key setup factors through the exact recorded
issuer body, with no change to the physical SHA or SHAKE caches. -/
theorem registeredSetupKeyedEarly_labeled_body (pub : Fin honest → PublicKey)
    (label : ByteArray → ByteArray) (sha : SharedShaXmd.Cache) (shake : LocalShakeCache) :
    evalMixed (simulateQ (labelMixedPort label)
      (registeredSetupKeyedEarly base I schema choose pre (Nonce := Nonce) pub)) sha shake =
    (do let k ← I.keyGen
        let z ← evalMixed (simulateQ (labelMixedPort label)
          (recordPrefix (registeredIssuerBody base I schema choose pre pub k))) sha shake
        match z.1.1.1.1 with
        | none => pure (((none,z.1.1.2),z.1.2),z.2)
        | some ctx => do
          let nonce ← ($ᵗ Nonce)
          pure (((some ((k,ctx),nonce),z.1.1.2),z.1.2),z.2)) := by
  rw [registeredSetupKeyedEarly_body]
  simp only [simulateQ_bind, labelMixedPort_coins, evalMixed_bind,
    evalMixed_liftCoins_here, bind_map_left]
  apply bind_congr
  intro k
  apply bind_congr
  rintro ⟨⟨⟨⟨prepared,history⟩,reads⟩,nextSha⟩,nextShake⟩
  cases prepared with
  | none => simp [evalMixed]
  | some ctx =>
    simp only [simulateQ_bind, labelMixedPort_coins, evalMixed_bind,
      evalMixed_liftCoins_here, bind_map_left]
    apply bind_congr
    intro nonce
    simp [evalMixed]


/-- Attach the independent nonce after a successful recorded BBS issuance.
The signing history is retained in the input for the game coupling. -/
noncomputable def registeredKeyedNonceFinish (k : I.K)
    (z : (((Option Ctx × List (Fin L → BLSScalar)) × List PrefixHashRead) ×
      SharedShaXmd.Cache) × LocalShakeCache) :
    ProbComp ((KCaptured × SharedShaXmd.Cache) × LocalShakeCache) :=
  match z.1.1.1.1 with
  | none => pure (((none,z.1.1.2),z.1.2),z.2)
  | some ctx => do
    let nonce ← ($ᵗ Nonce)
    pure (((some ((k,ctx),nonce),z.1.1.2),z.1.2),z.2)

/-- The nonce-bearing recorded setup, with both lazy caches and logical reads,
is exactly the BBS signing-game prefix at the physically tagged SHA addresses. -/
theorem registeredSetupKeyed_labeled_signGame (pub : Fin honest → PublicKey)
    (label : ByteArray → ByteArray) (sha : SharedShaXmd.Cache) (shake : LocalShakeCache) :
    evalMixed (simulateQ (labelMixedPort label)
      (registeredSetupKeyedRecorded base I schema choose pre (Nonce := Nonce) pub)) sha shake =ᵈ
    (do let k ← I.keyGen
        let z ← (fun (z : GamePrefix) => ((((z.1.1,z.2),z.1.2.2),z.1.2.1.1),z.1.2.1.2)) <$>
          (simulateQ (signImpl I k)
            ((simulateQ (RegisteredIssuer.recordIssuerLabeledLive
              (G1 := BlsG1) (L := L) label)
              (RegisteredIssuer.publicPrefixForwardRaw I schema choose pre pub (I.pk k))).run
              ((sha,shake),[]))).run []
        registeredKeyedNonceFinish base I schema (Nonce := Nonce) k z) := by
  apply (registeredSetupKeyed_labeled_reorder base I schema choose pre pub label sha shake).trans
  rw [registeredSetupKeyedEarly_labeled_body]
  apply EvalDistEq.bind_right
  intro k
  have law := RegisteredIssuer.publicPrefixForwardRaw_labeledLive_joint I schema choose pre
    pub k label sha shake
  change (fun (z : GamePrefix) => ((((z.1.1,z.2),z.1.2.2),z.1.2.1.1),z.1.2.1.2)) <$>
    (simulateQ (signImpl I k)
      ((simulateQ (RegisteredIssuer.recordIssuerLabeledLive (G1 := BlsG1) (L := L) label)
        (RegisteredIssuer.publicPrefixForwardRaw I schema choose pre pub (I.pk k))).run
        ((sha,shake),[]))).run [] =
    evalMixed (simulateQ (labelMixedPort label)
      (recordPrefix (registeredIssuerBody base I schema choose pre pub k))) sha shake at law
  rw [← law]
  exact EvalDistEq.rfl


local notation "KStage" => ((KCaptured × LocalShakeCache) × Logs honest)

/-- The actual native keyed prefix, including its physical SHA cache and
local SHAKE cache, is the tagged-address BBS signing-game prefix. -/
theorem registeredSearchSetupRawKeyed_signGame (keys : Fin honest → EnrollmentSecret) :
    runPublic (registeredSearchSetupRawKeyed base I schema choose pre (Nonce := Nonce) keys)
      (fun _ => none) =ᵈ
    ((fun (z : ((KCaptured × SharedShaXmd.Cache) × LocalShakeCache)) =>
      (((z.1.1,z.2),(fun _ => [] : Logs honest)),z.1.2)) <$>
      (do let k ← I.keyGen
          let z ← (fun (z : GamePrefix) =>
            ((((z.1.1,z.2),z.1.2.2),z.1.2.1.1),z.1.2.1.2)) <$>
            (simulateQ (signImpl I k)
              ((simulateQ (RegisteredIssuer.recordIssuerLabeledLive
                (G1 := BlsG1) (L := L) (replayAddress 0))
                (RegisteredIssuer.publicPrefixForwardRaw I schema choose pre
                  (honestPublicKey ∘ keys) (I.pk k))).run
                (((fun _ => none : SharedShaXmd.Cache),(fun _ => none : LocalShakeCache)),[]))).run []
          registeredKeyedNonceFinish base I schema (Nonce := Nonce) k z)) := by
  rw [registeredSearchSetupRawKeyed_labeled_eval]
  exact (registeredSetupKeyed_labeled_signGame base I schema choose pre
    (honestPublicKey ∘ keys) (replayAddress 0) (fun _ => none) (fun _ => none)).map _

end DeviceBinding.AnonymousEnrollment.Search
