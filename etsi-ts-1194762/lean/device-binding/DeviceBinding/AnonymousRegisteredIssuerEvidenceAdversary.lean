-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredIssuerGameEvidence
import DeviceBinding.AnonymousRegisteredUnexplainedReductions

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

variable {L limbs N honest controlled : Nat} {State Nonce : Type} [SampleableType Nonce]
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (schema : Schema L base.transfer.bx limbs)
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
variable (encode : Nonce → AnnexVerifierNonce)
local notation "Ctx" => PublicPrefix schema I.PK BlsG1 State honest controlled
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled
local notation "GamePorts" => (unifSpec + SignSpec BLSScalar BlsG1 L)

/-- The BBS game adversary needs only the public key. It sends issuance to the
challenger, executes the exact native registered SHA/SHAKE prefix and samples
the physical wallet rows from the same lazy SHA cache. -/
noncomputable def registeredIssuerGameEvidenceAt (pk : I.PK) (p : Profile)
    (S T U V : Nat) : OracleComp GamePorts (Option E) := do
  let keys ← liftComp (sampleHonestKeys honest) GamePorts
  let z ← (simulateQ (RegisteredIssuer.recordIssuerLabeledLive
    (G1 := BlsG1) (L := L) (replayAddress 0))
    (RegisteredIssuer.publicPrefixForwardRaw I schema choose pre
      (honestPublicKey ∘ keys) pk)).run
      (((fun _ => none : SharedShaXmd.Cache),(fun _ => none : LocalShakeCache)),[])
  match z.1 with
  | none => pure none
  | some ctx => do
    let n ← liftComp ($ᵗ Nonce) GamePorts
    let rows ← liftComp (Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (registeredRawRows base I v parsed req source keys p ctx.issuerKey (encode n).val
        (wallet ctx.walletState n) S T U V z.2.1.2 (fun _ => [])) z.2.1.1) GamePorts
    pure (registeredEvidence base I schema p ctx n z.2.2 rows)


private theorem gameCoins_signFree {A : Type} (P : ProbComp A) :
    IsQueryBoundP (liftComp P GamePorts) (fun q => q.isRight = true) 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q cont ih =>
    rw [liftComp_bind, liftComp_query, ← Nat.zero_add 0]
    exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 (by simp))
      (fun r _ => ih r)

/-- Only the original `pre` issue calls become BBS signing queries. The
nonce and physical row suffix consume no BBS signing query. -/
theorem registeredIssuerGameEvidenceAt_signBudget (pk : I.PK) (p : Profile)
    (S T U V qSign : Nat)
    (issueCount : ∀ pk owners, IsQueryBoundP (pre pk owners) (fun q => q.isRight = true) qSign) :
    IsQueryBoundP (registeredIssuerGameEvidenceAt base I v parsed req source schema choose pre
      wallet encode pk p S T U V) (fun q : (unifSpec + SignSpec BLSScalar BlsG1 L).Domain => q.isRight = true) qSign := by
  have h : IsQueryBoundP (registeredIssuerGameEvidenceAt base I v parsed req source schema choose pre
      wallet encode pk p S T U V) (fun q : (unifSpec + SignSpec BLSScalar BlsG1 L).Domain =>
      q.isRight = true) (0 + qSign) := by
    unfold registeredIssuerGameEvidenceAt
    have hkeys := gameCoins_signFree (L := L) (sampleHonestKeys honest)
    refine isQueryBoundP_bind (n := 0) (m := qSign) hkeys (fun keys _ => ?_)
    have hprefix := RegisteredIssuer.publicPrefixLabeledLiveGame_signBudget I schema choose pre
      (honestPublicKey ∘ keys) pk (replayAddress 0) qSign issueCount
      (((fun _ => none : SharedShaXmd.Cache),(fun _ => none : LocalShakeCache)),[])
    refine isQueryBoundP_bind (n := qSign) (m := 0) hprefix (fun z _ => ?_)
    cases z.1 with
    | none => exact isQueryBoundP_pure _ _ 0
    | some ctx =>
      have hn := gameCoins_signFree (L := L) ($ᵗ Nonce)
      refine isQueryBoundP_bind (n := 0) (m := 0) hn (fun n _ => ?_)
      have hrows := gameCoins_signFree (L := L) (Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredRawRows base I v parsed req source keys p ctx.issuerKey (encode n).val
          (wallet ctx.walletState n) S T U V z.2.1.2 (fun _ => [])) z.2.1.1)
      exact isQueryBoundP_bind (n := 0) (m := 0) hrows (fun _ _ => isQueryBoundP_pure _ _ 0)

  simpa only [Nat.zero_add] using h

/-- Simulating the game adversary with the sampled issuer key exposes the
same successful signing history after the complete physical row suffix. -/
theorem registeredIssuerGameEvidenceAt_run (k : I.K) (p : Profile)
    (S T U V : Nat) :
    (simulateQ (signImpl I k)
      (registeredIssuerGameEvidenceAt base I v parsed req source schema choose pre
        wallet encode (I.pk k) p S T U V)).run [] =
    (do let keys ← sampleHonestKeys honest
        let z ← (simulateQ (signImpl I k)
          ((simulateQ (RegisteredIssuer.recordIssuerLabeledLive
            (G1 := BlsG1) (L := L) (replayAddress 0))
            (RegisteredIssuer.publicPrefixForwardRaw I schema choose pre
              (honestPublicKey ∘ keys) (I.pk k))).run
              (((fun _ => none : SharedShaXmd.Cache),(fun _ => none : LocalShakeCache)),[]))).run []
        match z.1.1 with
        | none => pure (none,z.2)
        | some ctx => do
          let n ← ($ᵗ Nonce)
          let rows ← Signing.Table.run (fun _ => $ᵗ BindingDigest)
            (registeredRawRows base I v parsed req source keys p ctx.issuerKey (encode n).val
              (wallet ctx.walletState n) S T U V z.1.2.1.2 (fun _ => [])) z.1.2.1.1
          pure (registeredEvidence base I schema p ctx n z.1.2.2 rows,z.2)) := by
  simp only [registeredIssuerGameEvidenceAt, simulateQ_bind, StateT.run_bind,
    signImpl_liftComp, bind_map_left, map_bind, simulateQ_pure, StateT.run_pure,
    pure_bind]
  apply bind_congr
  intro keys
  apply bind_congr
  rintro ⟨⟨prepared,st⟩,history⟩
  cases prepared with
  | none => rfl
  | some ctx =>
    simp only [simulateQ_bind, StateT.run_bind, signImpl_liftComp, bind_map_left,
      map_bind, simulateQ_pure, StateT.run_pure, pure_bind]

/-- For fixed honest enrollment keys, the real keyed evidence suffix is the
physical-address signing-game prefix followed by the same lazy SHA rows. -/
theorem registeredEvidenceKeyedForKeys_signGame (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (S T U V : Nat) :
    Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (registeredSearchSetupRawKeyed base I schema choose pre keys >>=
        registeredEvidenceAfterKeyed base I v parsed req source schema wallet encode
          keys p S T U V) (fun _ => none) =ᵈ
    (do let k ← I.keyGen
        let z ← (simulateQ (signImpl I k)
          ((simulateQ (RegisteredIssuer.recordIssuerLabeledLive
            (G1 := BlsG1) (L := L) (replayAddress 0))
            (RegisteredIssuer.publicPrefixForwardRaw I schema choose pre
              (honestPublicKey ∘ keys) (I.pk k))).run
              (((fun _ => none : SharedShaXmd.Cache),(fun _ => none : LocalShakeCache)),[]))).run []
        match z.1.1 with
        | none => pure none
        | some ctx => do
          let n ← ($ᵗ Nonce)
          let rows ← Signing.Table.run (fun _ => $ᵗ BindingDigest)
            (registeredRawRows base I v parsed req source keys p ctx.issuerKey (encode n).val
              (wallet ctx.walletState n) S T U V z.1.2.1.2 (fun _ => [])) z.1.2.1.1
          pure ((registeredEvidence base I schema p ctx n z.1.2.2 rows).map (Prod.mk k))) := by
  change Prod.fst <$> runPublic
    (registeredSearchSetupRawKeyed base I schema choose pre keys >>=
      registeredEvidenceAfterKeyed base I v parsed req source schema wallet encode keys p S T U V)
    (fun _ => none) =ᵈ _
  rw [rawRun_bind, map_bind]
  have law := registeredSearchSetupRawKeyed_signGame base I schema choose pre (Nonce := Nonce) keys
  apply (law.bind_left (fun st => Prod.fst <$>
    runPublic (registeredEvidenceAfterKeyed base I v parsed req source schema wallet encode
      keys p S T U V st.1) st.2)).trans
  simp only [map_bind, bind_map_left, bind_assoc]
  apply EvalDistEq.bind_right
  intro k
  apply EvalDistEq.bind_right
  intro z
  cases h : z.1.1 with
  | none => simp [registeredKeyedNonceFinish, registeredEvidenceAfterKeyed, h,
    runPublic, Signing.Table.run]
  | some ctx => simp [registeredKeyedNonceFinish, registeredEvidenceAfterKeyed, h,
    rawRun_map, Signing.Table.run, runPublic, Functor.map_map, Function.comp_def]

end DeviceBinding.AnonymousEnrollment.Search
