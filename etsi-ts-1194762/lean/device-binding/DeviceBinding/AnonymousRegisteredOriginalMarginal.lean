-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredFirstPassLaw
import DeviceBinding.AnonymousRegisteredPrefixScanCost

/-! # The registered native replay retains the frozen wallet original -/

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon Rewinding

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {honest controlled limbs N L width : Nat} {State Nonce : Type} [SampleableType Nonce]
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (full : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (schema : Schema L width limbs)
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray) (encode : Nonce → ByteArray)

local notation "Ctx" => PublicPrefix schema I.PK BlsG1 State honest controlled
local notation "OriginalRow" => LayoutRow base × WalletLog honest
local notation "Orig" => Original schema I.PK Nonce BlsG1 honest controlled

/-- The selected row retains the original signing history under its logical
messages, indexed by every honest registered device. -/
def originalFromRow (p : Profile) (setup : Ctx) (nonce : Nonce) (row : OriginalRow) : Orig :=
  ⟨setup.registry,setup.issued,setup.issuerKey,setup.domain,p,nonce,row.1.original.wire,
    row.1.original.accepted,byDevice row.2⟩

omit [SampleableType Nonce] in
theorem registeredEvidence_original (p : Profile) (setup : Ctx) (n : Nonce) (reads : List PrefixHashRead)
    (rows : List OriginalRow) :
    (registeredEvidence base I schema p setup n reads rows).map RegisteredEvidence.original =
      rows.getLast?.map (originalFromRow base I schema p setup n) := by
  unfold registeredEvidence
  cases rows.getLast? <;> rfl

private theorem walletFixed_verifier {A : Type} (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (tab : Key honest → Reply) (P : OracleComp VerifierReads A) (log : Signing.PassLog P256Scalar (SignRequest honest)) :
    (simulateQ (walletFixed sha shake tab) (simulateQ Search.verifierPort P)).run log =
      pure (evalVerifierReads sha shake P, log) := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q cont ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    cases q with
    | inl k =>
      simp only [Search.verifierPort, simulateQ_spec_query, walletFixed, Search.answersAt, StateT.run, pure_bind]
      simpa only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, evalVerifierReads, Search.verifierPort,
        walletFixed, Search.answersAt, StateT.run, pure_bind] using ih (sha k)
    | inr k =>
      simp only [Search.verifierPort, simulateQ_spec_query, walletFixed, Search.answersAt, StateT.run, pure_bind]
      simpa only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, evalVerifierReads, Search.verifierPort,
        walletFixed, Search.answersAt, StateT.run, pure_bind] using ih (shake k)

private theorem walletFixed_readCenter (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (tab : Key honest → Reply) (root : BindingDigest) (payload : ByteArray)
    (log : Signing.PassLog P256Scalar (SignRequest honest)) :
    (simulateQ (walletFixed sha shake tab) (readCenter root payload)).run log =
      pure (⟨root,sha (b0Key payload bbsTag)⟩,log) := rfl

omit [SampleableType Nonce] in
/-- In a common SHA, SHAKE and signature world, the original projection of
one registered row agrees with the existing frozen original reader. -/
theorem registeredRow_first_fixed (p : Profile) (st : Ctx) (n : Nonce) (prior : List PrefixHashRead)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (tab : Key honest → Reply) :
    (fun z => some (originalFromRow base I schema p st n (z.1,z.2.2))) <$>
        (simulateQ (walletFixed sha shake tab) (registeredRow base I v parsed req full p st.issuerKey (encode n)
          (wallet st.walletState n))).run (0,[]) =
    Prod.fst <$> (simulateQ (walletFixed sha shake tab) (registeredFirst I schema wallet p
      (encodedRegisteredReader base I encode req full) (some (st,n,prior)))).run (0,[]) := by
  simp only [registeredRow, registeredFirst, walletCopy, simulateQ_bind, StateT.run_bind, map_bind]
  have copy := byDevice_fixedWallet sha shake tab (wallet st.walletState n) (0,[])
  change (simulateQ (walletFixed sha shake tab) ((simulateQ walletRecord (wallet st.walletState n)).run
    (fun _ => []))).run (0,[]) = _ at copy
  rw [copy, bind_map_left]
  apply bind_congr
  rintro ⟨wire, log⟩
  simp only [walletFixed_verifier, pure_bind, originalFromRow]
  cases selected : evalVerifierReads sha shake (parsedReadback base req full I v parsed p st.issuerKey (encode n) wire) with
  | none => rfl
  | some obs =>
    simp only [simulateQ_bind, StateT.run_bind, walletFixed_readCenter, pure_bind]
    rfl

private theorem fixedPorts_map {A B : Type} (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp (Ports honest) A) (f : A → B) (logs : Logs honest) :
    fixedRun sha keys (f <$> P) logs = (fun z => (f z.1,z.2)) <$> fixedRun sha keys P logs := by
  simp only [fixedRun, run, simulateQ_map, StateT.run_map]

private theorem fixedCoins (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    {A : Type} (P : ProbComp A) (logs : Logs honest) :
    fixedRun sha keys (liftComp P (Ports honest)) logs = (fun a => (a,logs)) <$> P := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q cont ih =>
    rw [liftComp_bind, fixedBind, liftComp_query]
    change (fixedRun sha keys ((Ports honest).query (.inl (.inl q))) logs >>= _) = _
    rw [fixedCoin]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply] at ih ⊢
    exact bind_congr ih

private theorem fixedCompiled_bind {A B : Type} (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp (Requests honest) A) (next : A → OracleComp (Requests honest) B) (c : Cache honest) (logs : Logs honest) :
    fixedRun sha keys (compiled (P >>= next) c) logs = (fixedRun sha keys (compiled P c) logs >>= fun z =>
      fixedRun sha keys (compiled (next z.1.1) z.1.2) z.2) := by
  simp only [compiled, simulateQ_bind, StateT.run_bind, fixedBind]

private theorem fixedCompiled_pure {A : Type} (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (a : A) (c : Cache honest) (logs : Logs honest) :
    fixedRun sha keys (compiled (pure a) c) logs = pure ((a,c),logs) := rfl

private theorem walletPass_pure {A : Type} (route : ByteArray → ByteArray) (a : A)
    (tape : fixedTape.World) (initial : LocalShakeCache) :
    walletPass (honest := honest) route (pure a) tape initial = pure ((a,[]),tape,initial) := rfl

omit [SampleableType Nonce] in
private theorem registeredRows_first_marginal (p : Profile) (st : Ctx) (nonce : Nonce) (prior : List PrefixHashRead)
    (S T U V : Nat) (words : Fin S → Prefix128) (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (initial : LocalShakeCache) (logs : Logs honest) :
    (fun z => (registeredEvidence base I schema p st nonce prior z.1.1.1).map RegisteredEvidence.original) <$>
      fixedRun sha keys (compiled (registeredRows base I v parsed req full p st.issuerKey (encode nonce)
        (wallet st.walletState nonce) S T U V words initial) (fun _ => none)) logs =ᵈ
    (fun z => z.1.1.1.1) <$>
      fixedRun sha keys (compiled (walletPass (replayAddress 0) (registeredFirst I schema wallet p
        (encodedRegisteredReader base I encode req full) (some (st,nonce,prior))) fixedTape.empty initial) (fun _ => none)) logs := by
  simp only [registeredEvidence_original]
  unfold registeredRows passCount
  rw [Nat.one_add]
  refine (allPasses_first_law sha keys _ _ _ rfl _ initial logs
    (fun x => x.map (originalFromRow base I schema p st nonce))).trans ?_
  refine firstWalletPass_map_law sha keys (replayAddress 0) _ _
    (fun row => some (originalFromRow base I schema p st nonce row)) Prod.fst initial logs ?_
  intro shake tab
  rw [registeredRow_first_fixed base I v parsed req full schema wallet encode p st nonce prior
    (sha ∘ replayAddress 0) shake tab]

private theorem registeredReplayClient_first_fixed (p : Profile) (S T U V : Nat)
    (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest) :
    (fun z => z.1.map RegisteredEvidence.original) <$>
      fixedRun sha keys (registeredReplayClient base I v parsed req full schema choose pre encode wallet p S T U V
        (honestPublicKey ∘ keys)) (fun _ => []) =ᵈ
    (fun z => z.1.1) <$>
      fixedRun sha keys (afterPrefix (replayAddress 0) (registeredSetup (Nonce := Nonce) I schema choose pre
        (honestPublicKey ∘ keys)) (registeredFirst I schema wallet p (encodedRegisteredReader base I encode req full))
        (fun _ _ => pure ())) (fun _ => []) := by
  simp only [registeredReplayClient, afterPrefix, fixedBind, map_bind]
  apply _root_.EvalDistEq.bind_right
  rintro ⟨⟨_ | ⟨st,nonce,prior⟩,initial⟩,logs⟩
  · simp only [afterWallet, registeredFirst, walletPass_pure, pure_bind, map_pure, fixedCompiled_pure,
      fixedPure, Option.map_none, fixedPorts_map]
    exact EvalDistEq.rfl
  · simp only [fixedBind, fixedCoins, bind_map_left, map_bind]
    let first := registeredFirst I schema wallet p (encodedRegisteredReader base I encode req full) (some (st,nonce,prior))
    let original := (fun z => z.1.1.1.1) <$>
      fixedRun sha keys (compiled (walletPass (replayAddress 0) first fixedTape.empty initial) (fun _ => none)) logs
    refine EvalDistEq.trans (my := original) ?_ ?_
    · refine (_root_.EvalDistEq.bind_right _ (fun words => ?_)).trans (OracleComp.EvalDistEq.bind_const _ _)
      simp only [fixedPure, map_pure]
      have one := registeredRows_first_marginal base I v parsed req full schema wallet encode p st nonce prior S T U V words sha keys initial logs
      rw [map_eq_bind_pure_comp] at one
      exact one
    · simp only [fixedPorts_map, afterWallet, fixedCompiled_bind, map_bind, Functor.map_map]
      simp only [map_pure, fixedCompiled_pure, bind_pure_comp]
      exact EvalDistEq.rfl

/-- The native registered replay preserves the exact frozen original
distribution, including issuance, nonce, wire, acceptance and all original
per-key signing histories. Search failure and registration abort are retained. -/
theorem registeredReplayClient_original (p : Profile) (S T U V : Nat) :
    (do let keys ← sampleHonestKeys honest
        Signing.Table.run (fun _ => $ᵗ BindingDigest)
          ((fun z : Option (RegisteredEvidence schema base I.PK Nonce honest controlled) × Logs honest =>
            z.1.map RegisteredEvidence.original) <$>
            run keys (registeredReplayClient base I v parsed req full schema choose pre encode wallet p S T U V
              (honestPublicKey ∘ keys)) (fun _ => [])) (fun _ => none)) =ᵈ
      runOriginal I schema p (encodedRegisteredReader base I encode req full) choose pre wallet := by
  refine (EvalDistEq.trans ?_ (registeredAfter_original I schema choose pre wallet p
    (encodedRegisteredReader base I encode req full) (fun _ _ _ => pure ())))
  apply _root_.EvalDistEq.bind_right
  intro keys
  apply rawRun_law
  intro sha
  simp only [simulateQ_map]
  exact registeredReplayClient_first_fixed base I v parsed req full schema choose pre wallet encode p S T U V keys sha

/-- Fixed-table interface for a setup selected using earlier public reads. -/
theorem registeredReplayClient_jointFirst (p : Profile) (S T U V : Nat)
    (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest) :
    (fun z => z.1.map RegisteredEvidence.original) <$>
      fixedRun sha keys (registeredReplayClient base I v parsed req full schema choose pre encode wallet p S T U V
        (honestPublicKey ∘ keys)) (fun _ => []) =ᵈ
    (fun z => z.1.1) <$>
      fixedRun sha keys (afterPrefix (replayAddress 0) (registeredSetup (Nonce := Nonce) I schema choose pre
        (honestPublicKey ∘ keys)) (registeredFirst I schema wallet p (encodedRegisteredReader base I encode req full))
        (fun _ _ => pure ())) (fun _ => []) := by
  exact registeredReplayClient_first_fixed base I v parsed req full schema choose pre wallet encode p S T U V keys sha

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
