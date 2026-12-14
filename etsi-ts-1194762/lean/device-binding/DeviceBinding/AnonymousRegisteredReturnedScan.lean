-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredForgeReduction

/-! Scan the exact public signature returned by the registered extractor,
under every enrolled public key and against the full physical signing log. -/
namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.ShakeFork
open scoped Classical
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private local instance : Module P256Scalar P256Point :=
  p256ScalarModule p256_order_annihilates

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
variable (p : Profile) (valid : base.transfer.Valid) (S T U V : Nat)
variable (check : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)

local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled
local notation "output" => registeredAccountabilityOutput base I v schema (fun n => (encode n).val)
  p valid S T U V (fun _ _ => check)
local notation "program" => registeredReplayClient base I v parsed req source schema choose pre
  (fun n => (encode n).val) wallet p S T U V

/-- The returned signature verifies at a retained honest key and remains
fresh in that keys complete physical signing history. -/
def registeredReturnedPhysicalFresh (z : Option E × Logs honest) : Prop :=
  ∃ (e : E) (accepted : RetainedAcceptance BlsG1 L limbs) (w : Recovery L limbs) (who : Fin honest), z.1 = some e ∧ e.original.accepted = some accepted ∧
    (output e).returned.map Prod.snd = some w ∧
    accepted.SignatureFits (e.original.registry.publicKey (.inl who)).val w.signature ∧
    Signing.Fresh (z.2 who) (replayAddress 0 accepted.view.target.message) w.signature

omit [SampleableType Nonce] in
/-- The explanation may be any honest issued row for the returned witness.
Its signature is scanned directly, so no relation to the first issued row
chosen internally by selectedRecovery is needed. -/
theorem completedHonestFresh_returnedFresh_or_point (z : Option E × Logs honest)
    (fresh : completedHonestFresh base I v schema encode p valid S T U V check z) :
    registeredReturnedPhysicalFresh base I v schema encode p valid S T U V check z ∨
    registeredPhysicalReplayPoint base I schema z := by
  obtain ⟨e,w,he,complete,returned,accepted,entry,who,explains,owner,messageFresh⟩ := fresh
  have fits : accepted.SignatureFits (e.original.registry.publicKey (.inl who)).val w.signature := by
    simpa only [entry.publicKey_matches,owner] using explains.signature
  by_cases novel : Signing.Fresh (z.2 who) (replayAddress 0 accepted.view.target.message) w.signature
  · exact Or.inl ⟨e,accepted,w,who,he,explains.retained,returned,fits,novel⟩
  · right
    refine ⟨e,accepted,who,he,explains.retained,messageFresh,?_⟩
    have point := (baseAcceptance_fits accepted (e.original.registry.publicKey (.inl who)).val w.signature).mpr fits
    exact Signing.pointSeen_of_late_repeat p256Generator
      (e.original.registry.publicKey (.inl who)).val
      (fun _ => InnerDigestSigning.p256Representative accepted.digest)
      (baseAcceptance accepted).view.target (z.2 who) w.signature point.1 novel


/-- The public postprocessor checks every enrolled key for both the exact
retained ECDSA equation and strong freshness in its copied full physical log. -/
noncomputable def returnedCandidate (pub : Fin honest → PublicKey)
    (logs : Logs honest) (e : E) : Option (Candidate honest) := do
  let accepted ← e.original.accepted
  let w ← (output e).returned.map Prod.snd
  let who ← (List.finRange honest).find? fun i =>
    decide (accepted.SignatureFits (pub i).val w.signature) &&
      decide (Signing.Fresh (logs i) (replayAddress 0 accepted.view.target.message) w.signature)
  pure ⟨who,replayAddress 0 accepted.view.target.message,w.signature⟩

/-- The only additional computation after the registered client is the
public verify-and-fresh scan. copyRun records the same physical replies and
per-key full history as the ordinary challenger. -/
noncomputable def returnedScanClient : Client honest := fun pub => do
  let (result,copy) ← copyRun (program pub) (fun _ => [])
  pure (result.bind (returnedCandidate base I v schema encode p valid S T U V check pub copy))

omit [SampleableType Nonce] in
private theorem returnedCandidate_sound (pub : Fin honest → PublicKey)
    (logs : Logs honest) (e : E) (sha : ByteArray → BindingDigest)
    (digest : ∀ accepted, e.original.accepted = some accepted →
      accepted.digest = sha (replayAddress 0 accepted.view.target.message))
    (claim : Candidate honest)
    (selected : returnedCandidate base I v schema encode p valid S T U V check pub logs e = some claim) :
    Wins pub logs claim (sha claim.message) := by
  unfold returnedCandidate at selected
  cases ha : e.original.accepted with
  | none => simp [ha] at selected
  | some accepted =>
    cases hr : (output e).returned.map Prod.snd with
    | none => simp [ha,hr] at selected
    | some w =>
      cases hf : (List.finRange honest).find? (fun i =>
          decide (accepted.SignatureFits (pub i).val w.signature) &&
            decide (Signing.Fresh (logs i) (replayAddress 0 accepted.view.target.message) w.signature)) with
      | none => simp [ha,hr,hf] at selected
      | some who =>
        simp [ha,hr,hf] at selected
        subst claim
        have checked := List.find?_some (p := fun i : Fin honest =>
          decide (accepted.SignatureFits (pub i).val w.signature) &&
            decide (Signing.Fresh (logs i) (replayAddress 0 accepted.view.target.message) w.signature)) hf
        obtain ⟨hfits,hfresh⟩ := Bool.and_eq_true_iff.mp checked
        have fits := of_decide_eq_true hfits
        have fresh := of_decide_eq_true hfresh
        change Signing.StrongWin p256XModOrder p256Generator (pub who).val
          (fun _ => InnerDigestSigning.p256Representative (sha (replayAddress 0 accepted.view.target.message)))
          (logs who) (replayAddress 0 accepted.view.target.message) w.signature
        have read := digest accepted ha
        exact ⟨by simpa only [read] using fits.2, fresh⟩


omit [SampleableType Nonce] in
private theorem returnedCandidate_complete (pub : Fin honest → PublicKey)
    (logs : Logs honest) (e : E) (accepted : RetainedAcceptance BlsG1 L limbs)
    (w : Recovery L limbs) (who : Fin honest)
    (ha : e.original.accepted = some accepted)
    (hr : (output e).returned.map Prod.snd = some w)
    (registry : e.original.registry.publicKey (.inl who) = pub who)
    (fits : accepted.SignatureFits (e.original.registry.publicKey (.inl who)).val w.signature)
    (fresh : Signing.Fresh (logs who) (replayAddress 0 accepted.view.target.message) w.signature) :
    (returnedCandidate base I v schema encode p valid S T U V check pub logs e).isSome := by
  have fitting : accepted.SignatureFits (pub who).val w.signature := by
    rw [← registry]
    exact fits
  have found : ((List.finRange honest).find? (fun i =>
      decide (accepted.SignatureFits (pub i).val w.signature) &&
      decide (Signing.Fresh (logs i) (replayAddress 0 accepted.view.target.message) w.signature))).isSome :=
    List.find?_isSome.mpr ⟨who,List.mem_finRange who,
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true fitting,decide_eq_true fresh⟩⟩
  cases hs : (List.finRange honest).find? (fun i =>
      decide (accepted.SignatureFits (pub i).val w.signature) &&
      decide (Signing.Fresh (logs i) (replayAddress 0 accepted.view.target.message) w.signature)) with
  | none => simp [hs] at found
  | some i => simp [returnedCandidate,ha,hr,hs]


private theorem registeredReturnedPhysicalFresh_fixedCandidate
    (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest)
    {z : Option E × Logs honest}
    (seen : z ∈ support (simulateQ (Signing.Table.fixed sha)
      (MultiUser.run keys (program (honestPublicKey ∘ keys)) (fun _ => []))))
    (fresh : registeredReturnedPhysicalFresh base I v schema encode p valid S T U V check z) :
    ∃ claim, z.1.bind (returnedCandidate base I v schema encode p valid S T U V check
        (honestPublicKey ∘ keys) z.2) = some claim ∧
      Wins (honestPublicKey ∘ keys) z.2 claim (sha claim.message) := by
  obtain ⟨e,accepted,w,who,he,ha,hr,fits,novel⟩ := fresh
  have facts := registeredReplayClient_fixedFacts base I v parsed req source schema choose pre wallet encode
    p S T U V keys sha seen he
  have found := returnedCandidate_complete base I v schema encode p valid S T U V check
    (honestPublicKey ∘ keys) z.2 e accepted w who ha hr (facts.1 who) fits novel
  cases hc : returnedCandidate base I v schema encode p valid S T U V check
      (honestPublicKey ∘ keys) z.2 e with
  | none => simp [hc] at found
  | some claim =>
    refine ⟨claim,by simp [he,hc],?_⟩
    exact returnedCandidate_sound base I v schema encode p valid S T U V check
      (honestPublicKey ∘ keys) z.2 e sha facts.2 claim hc


private noncomputable def returnedScanScore (keys : Fin honest → EnrollmentSecret)
    (sha : ByteArray → BindingDigest) (z : Option E × Logs honest) : Bool :=
  match z.1.bind (returnedCandidate base I v schema encode p valid S T U V check
      (honestPublicKey ∘ keys) z.2) with
  | none => false
  | some claim => decide (Wins (honestPublicKey ∘ keys) z.2 claim (sha claim.message))

private theorem returnedScanTrial_fixedScore (keys : Fin honest → EnrollmentSecret)
    (sha : ByteArray → BindingDigest) :
    simulateQ (Signing.Table.fixed sha)
      (trial keys (returnedScanClient base I v parsed req source schema choose pre wallet encode
        p valid S T U V check)) =
    (returnedScanScore base I v schema encode p valid S T U V check keys sha) <$>
      simulateQ (Signing.Table.fixed sha)
        (MultiUser.run keys (program (honestPublicKey ∘ keys)) (fun _ => [])) := by
  let pub := honestPublicKey ∘ keys
  have hcopy : MultiUser.run keys
      (returnedScanClient base I v parsed req source schema choose pre wallet encode
        p valid S T U V check pub) (fun _ => []) =
      (fun z => (z.1.bind (returnedCandidate base I v schema encode p valid S T U V check
        pub z.2),z.2)) <$>
        MultiUser.run keys (program pub) (fun _ => []) := by
    unfold returnedScanClient
    rw [MultiUser.run_bind, MultiUser.copyRun_exact]
    simp [MultiUser.run, simulateQ_pure, map_eq_bind_pure_comp]
  unfold trial
  dsimp only
  rw [hcopy]
  simp only [simulateQ_bind, map_eq_bind_pure_comp, bind_assoc]
  apply bind_congr
  rintro ⟨e,logs⟩
  cases h : e.bind (returnedCandidate base I v schema encode p valid S T U V check
      pub logs) with
  | none => simp [returnedScanScore,pub,h]
  | some claim => simp [returnedScanScore,pub,h,raw,Signing.Table.fixed]

private theorem returnedPhysicalFresh_fixedScore
    (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest)
    {z : Option E × Logs honest}
    (seen : z ∈ support (simulateQ (Signing.Table.fixed sha)
      (MultiUser.run keys (program (honestPublicKey ∘ keys)) (fun _ => []))))
    (fresh : registeredReturnedPhysicalFresh base I v schema encode p valid S T U V check z) :
    returnedScanScore base I v schema encode p valid S T U V check keys sha z = true := by
  obtain ⟨claim,hclaim,wins⟩ := registeredReturnedPhysicalFresh_fixedCandidate
    base I v parsed req source schema choose pre wallet encode p valid S T U V check keys sha seen fresh
  simp [returnedScanScore,hclaim,wins]

private theorem returnedPhysicalFresh_fixed_le_trial
    (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest) :
    Pr{let z ← (simulateQ (Signing.Table.fixed sha)
      (MultiUser.run keys (program (honestPublicKey ∘ keys)) (fun _ => [])))}[
        registeredReturnedPhysicalFresh base I v schema encode p valid S T U V check z] ≤
    Pr{let won ← (simulateQ (Signing.Table.fixed sha)
      (trial keys (returnedScanClient base I v parsed req source schema choose pre wallet encode
        p valid S T U V check)))}[won = true] := by
  rw [returnedScanTrial_fixedScore base I v parsed req source schema choose pre wallet encode
    p valid S T U V check keys sha, prEvent_map]
  exact prEvent_mono_of_support _ _ _
    (fun z seen fresh => returnedPhysicalFresh_fixedScore base I v parsed req source schema choose pre
      wallet encode p valid S T U V check keys sha seen fresh)


private theorem returnedPhysicalFresh_le_trial
    (keys : Fin honest → EnrollmentSecret) :
    Pr{let z ← (Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (MultiUser.run keys (program (honestPublicKey ∘ keys)) (fun _ => [])) (fun _ => none))}[
        registeredReturnedPhysicalFresh base I v schema encode p valid S T U V check z] ≤
    Pr{let won ← (Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (trial keys (returnedScanClient base I v parsed req source schema choose pre wallet encode
        p valid S T U V check)) (fun _ => none))}[won = true] := by
  have h := tableRun_le_add_of_fixed
    (MultiUser.run keys (program (honestPublicKey ∘ keys)) (fun _ => []))
    (trial keys (returnedScanClient base I v parsed req source schema choose pre wallet encode
      p valid S T U V check))
    (fun _ => none)
    (registeredReturnedPhysicalFresh base I v schema encode p valid S T U V check)
    (fun won => won = true) 0
    (fun sha => by
      simpa only [add_zero] using
        (returnedPhysicalFresh_fixed_le_trial base I v parsed req source schema choose pre
          wallet encode p valid S T U V check keys sha))
  simpa only [add_zero] using h

/-- The direct public all-key scan bounds the fresh returned-signature event
in the actual registered evidence run by the multi-user strong ECDSA game. -/
theorem registeredReturnedPhysicalFresh_le_advantage :
    Pr{let z ← (registeredEvidenceRun base I v parsed req source schema choose pre wallet encode
      p S T U V)}[registeredReturnedPhysicalFresh base I v schema encode p valid S T U V check z] ≤
    advantage (returnedScanClient base I v parsed req source schema choose pre wallet encode
      p valid S T U V check) := by
  have h := prEvent_bind_le_add (sampleHonestKeys honest)
    (fun keys => Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (MultiUser.run keys (program (honestPublicKey ∘ keys)) (fun _ => [])) (fun _ => none))
    (fun keys => Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (trial keys (returnedScanClient base I v parsed req source schema choose pre wallet encode
        p valid S T U V check)) (fun _ => none))
    (registeredReturnedPhysicalFresh base I v schema encode p valid S T U V check)
    (fun won => won = true) 0
    (fun keys => by
      simpa only [add_zero] using returnedPhysicalFresh_le_trial base I v parsed req source
        schema choose pre wallet encode p valid S T U V check keys)
  calc
    Pr{let z ← (registeredEvidenceRun base I v parsed req source schema choose pre wallet encode
        p S T U V)}[registeredReturnedPhysicalFresh base I v schema encode p valid S T U V check z] ≤
      Pr{let won ← (Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (MultiUser.program (returnedScanClient base I v parsed req source schema choose pre wallet
          encode p valid S T U V check)) (fun _ => none))}[won = true] := by
        rw [MultiUser.program, tableRun_liftComp_bind]
        simpa only [registeredEvidenceRun, add_zero] using h
    _ = advantage (returnedScanClient base I v parsed req source schema choose pre wallet encode
      p valid S T U V check) := rfl



private theorem returnedCoins_shaFree {A : Type} (P : ProbComp A) :
    IsQueryBoundP (liftComp P (Ports honest)) (fun q => q.isRight = true) 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q cont ih =>
    rw [liftComp_bind, liftComp_query, ← Nat.zero_add 0]
    exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 (by simp))
      (fun r _ => ih r)

/-- The producer only calls the source at the encoded nonce selected by
the registered prefix. A source budget on those reached nonce bytes suffices. -/
private theorem registeredReplayClient_shaBudget_atEncode
    (pub : Fin honest → PublicKey) (qKeys qIssue h s r : Nat)
    (keyBound : IsQueryBoundP (choose pub) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ pk (n : Nonce) wire,
      IsQueryBoundP (source p pk (encode n).val wire) (fun _ => True) r) :
    let reads := limbs*base.transfer.reps+18+nativePaQueries p
    IsQueryBoundP (program pub) (fun q => q.isRight = true)
      ((qKeys+qIssue)+(passCount p limbs S T U V*(3*(h+2*r+reads+2)+s)+fieldRoleCount p*U)) := by
  intro reads
  unfold registeredReplayClient
  apply isQueryBoundP_bind (registeredPrefixPorts_shaBudget I schema choose pre (Nonce := Nonce) pub
    qKeys qIssue keyBound issueBound)
  rintro ⟨_ | ⟨st,n,prior⟩,shake⟩ _
  · exact isQueryBoundP_pure _ _ _
  · rw [← Nat.zero_add (passCount p limbs S T U V*(3*(h+2*r+reads+2)+s)+fieldRoleCount p*U)]
    apply isQueryBoundP_bind (returnedCoins_shaFree _)
    intro words _
    exact isQueryBoundP_bind (m := 0) (registeredRows_shaBudget base I v parsed req source p
      st.issuerKey (encode n).val (wallet st.walletState n) S T U V words shake _ h s r reads
      (walletBound st.walletState n) (signBound st.walletState n) (sourceBound st.issuerKey n)
      (registeredVerifierReads_publicBudget base.pedersen v parsed))
      (fun _ _ => isQueryBoundP_pure _ _ 0)

/-- The public all-key postprocessor adds no signing or SHA queries. The
approved SHA companion retains one spare read for the challenger final check. -/
theorem returnedScanClient_budgets (pub : Fin honest → PublicKey)
    (qKeys qIssue h s r : Nat)
    (keyBound : IsQueryBoundP (choose pub) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ pk (n : Nonce) wire,
      IsQueryBoundP (source p pk (encode n).val wire) (fun _ => True) r) :
    let reads := limbs*base.transfer.reps+18+nativePaQueries p
    IsQueryBoundP
      (returnedScanClient base I v parsed req source schema choose pre wallet encode
        p valid S T U V check pub)
      (fun q => nativeSignCost q = true) (passCount p limbs S T U V * s) ∧
    IsQueryBoundP
      (returnedScanClient base I v parsed req source schema choose pre wallet encode
        p valid S T U V check pub)
      (fun q => q.isRight = true)
      ((qKeys+qIssue)+(passCount p limbs S T U V*(3*(h+2*r+reads+2)+s)+fieldRoleCount p*U)+1) := by
  intro reads
  unfold returnedScanClient
  constructor
  · apply isQueryBoundP_bind (m := 0) (copyRun_budget _ _ _ _
      (registeredReplayClient_signBudget base I schema v parsed req source choose pre wallet
        (fun n => (encode n).val) p S T U V pub s signBound))
    intro z _
    exact isQueryBoundP_pure _ _ _
  · apply isQueryBoundP_bind (m := 1) (copyRun_budget _ _ _ _
      (registeredReplayClient_shaBudget_atEncode base I v parsed req source schema choose pre wallet
        encode p S T U V pub qKeys qIssue h s r keyBound issueBound walletBound signBound
        sourceBound))
    intro z _
    exact isQueryBoundP_pure _ _ _

/-- The approved direct returned-signature forger charges honest-fresh
completions to one multi-user strong ECDSA advantage and the actual replay
suffix point-collision bound. -/
theorem registeredHonestFresh_returnedScan_bound
    (s : Nat) (signBound : ∀ st n, IsQueryBoundP (wallet st n)
      (fun q => baseCost Sum.isRight q = true) s) :
    Pr{let z ← (registeredEvidenceRun base I v parsed req source schema choose pre wallet encode
      p S T U V)}[completedHonestFresh base I v schema encode p valid S T U V check z] ≤
    advantage (returnedScanClient base I v parsed req source schema choose pre wallet encode
      p valid S T U V check) +
      (replayPassCount p limbs S T U V * s) *
        (2 / ((p256Order - 9 : Nat) : ENNReal)) := by
  have split := completedHonestFresh_le_forgery_add_replay base I v parsed req source schema
    choose pre wallet encode p valid S T U V check
    (registeredReturnedPhysicalFresh base I v schema encode p valid S T U V check)
    (registeredPhysicalReplayPoint base I schema)
    (fun z _ fresh => completedHonestFresh_returnedFresh_or_point base I v schema encode
      p valid S T U V check z fresh)
    ((replayPassCount p limbs S T U V * s) *
      (2 / ((p256Order - 9 : Nat) : ENNReal)))
    (registeredEvidenceRun_replayCollision base I v parsed req source choose pre wallet
      schema encode p S T U V s signBound)
  exact split.trans (add_le_add_left
    (registeredReturnedPhysicalFresh_le_advantage base I v parsed req source schema
      choose pre wallet encode p valid S T U V check) _)

/-- Fixed-table interface for a setup selected using earlier public reads. -/
theorem returnedPhysicalFresh_jointTrial
    (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest) :
    Pr{let z ← (simulateQ (Signing.Table.fixed sha)
      (MultiUser.run keys (program (honestPublicKey ∘ keys)) (fun _ => [])))}[
        registeredReturnedPhysicalFresh base I v schema encode p valid S T U V check z] ≤
    Pr{let won ← (simulateQ (Signing.Table.fixed sha)
      (trial keys (returnedScanClient base I v parsed req source schema choose pre wallet encode
        p valid S T U V check)))}[won = true] := by
  exact returnedPhysicalFresh_fixed_le_trial base I v parsed req source schema choose pre wallet encode p valid S T U V check keys sha

end DeviceBinding.AnonymousEnrollment.Search
