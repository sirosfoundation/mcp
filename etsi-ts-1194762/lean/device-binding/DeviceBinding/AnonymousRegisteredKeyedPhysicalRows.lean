-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredEvidenceKeyed
import DeviceBinding.AnonymousPhysicalSearchLoss
import DeviceBinding.AnonymousRegisteredHonestFreshBound

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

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
local notation "KCaptured" => Option ((I.K × Ctx) × Nonce) × List PrefixHashRead
local notation "KStage" => (KCaptured × LocalShakeCache) × Logs honest
local notation "Row" => LayoutRow base × WalletLog honest

/-- A reached keyed prefix has the ordinary registered prefix cache
invariants after the issuer secret is erased. -/
theorem registeredSearchSetupRawKeyed_live (keys : Fin honest → EnrollmentSecret)
    (st : KStage × Cache)
    (seen : st ∈ support (runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys)
      (fun _ => none))) :
    PrefixCacheAgrees st.1.1.1.2 st.2 st.1.1.2 := by
  have ordinary : (forgetKeyStage base I schema st.1,st.2) ∈ support
      (runPublic (registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys (fun _ => []))
        (fun _ => none)) := by
    rw [← registeredSearchSetupRawKeyed_project base I schema choose pre keys]
    simp only [runPublic, simulateQ_map, StateT.run_map, support_map]
    exact ⟨st,seen,rfl⟩
  exact (registeredPrefixPortsRecorded_live I schema choose pre (Nonce := Nonce)
    (honestPublicKey ∘ keys) keys (fun _ => []) ordinary).1

/-- The retained key of a reached keyed prefix really is the key used for
issuance; the equality survives the read logger and both public adapters. -/
theorem registeredSearchSetupRawKeyed_issuer (keys : Fin honest → EnrollmentSecret)
    (st : KStage × Cache)
    (seen : st ∈ support (runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys)
      (fun _ => none)))
    (k : I.K) (ctx : Ctx) (n : Nonce)
    (prepared : st.1.1.1.1 = some ((k,ctx),n)) : ctx.issuerKey = I.pk k := by
  have h0 : st.1 ∈ support (registeredSearchSetupRawKeyed base I schema choose pre keys) := by
    exact reached_of_simulateQ_run _ _ _ (by simpa only [runPublic] using seen)
  have h1 : st.1.1 ∈ support (registeredPrefixPortsKeyedRecorded base I schema choose pre
      (Nonce := Nonce) (honestPublicKey ∘ keys)) := by
    exact reached_of_simulateQ_run _ _ _ (by simpa only [registeredSearchSetupRawKeyed, MultiUser.run] using h0)
  have h2 : st.1.1 ∈ support (localRun
      (simulateQ (mixedWalletPort (honest := honest))
        (registeredSetupKeyedRecorded base I schema choose pre (Nonce := Nonce) (honestPublicKey ∘ keys)))
      (fun _ => none)) := by
    exact reached_of_simulateQ _ _ (by simpa only [registeredPrefixPortsKeyedRecorded] using h1)
  have h3 : st.1.1.1 ∈ support (simulateQ (mixedWalletPort (honest := honest))
      (registeredSetupKeyedRecorded base I schema choose pre (Nonce := Nonce) (honestPublicKey ∘ keys))) := by
    exact reached_of_simulateQ_run _ _ _ (by simpa only [localRun] using h2)
  have h4 : st.1.1.1 ∈ support
      (registeredSetupKeyedRecorded base I schema choose pre (Nonce := Nonce) (honestPublicKey ∘ keys)) :=
    reached_of_simulateQ _ _ h3
  simp only [registeredSetupKeyedRecorded, mem_support_bind_iff] at h4
  obtain ⟨⟨preOut,reads⟩,prefixSeen,rest⟩ := h4
  cases hp : preOut with
  | none =>
    simp only [hp, support_pure, Set.mem_singleton_iff] at rest
    have same := congrArg Prod.fst rest
    rw [prepared] at same
    cases same
  | some pair =>
    rcases pair with ⟨key,prectx⟩
    simp only [hp, mem_support_bind_iff] at rest
    obtain ⟨nonce,_,done⟩ := rest
    simp only [support_pure, Set.mem_singleton_iff] at done
    have same := congrArg Prod.fst done
    rw [prepared] at same
    injection same with samePair
    have hk : k = key := (Prod.mk.inj (Prod.mk.inj samePair).1).1
    have hc : ctx = prectx := (Prod.mk.inj (Prod.mk.inj samePair).1).2
    subst key
    subst prectx
    have sourceSeen : some (k,ctx) ∈ support (publicPrefixKeyed I schema choose pre
        (honestPublicKey ∘ keys)) := by
      have projected : some (k,ctx) ∈ support (Prod.fst <$>
        recordPrefix (publicPrefixKeyed I schema choose pre (honestPublicKey ∘ keys))) := by
        rw [support_map]
        exact ⟨(some (k,ctx),reads),by simpa only [hp] using prefixSeen,rfl⟩
      simpa only [recordPrefix_forget] using projected
    exact publicPrefixKeyed_issuer I schema choose pre (honestPublicKey ∘ keys)
      (some (k,ctx)) sourceSeen k ctx rfl

/-- At every reached keyed issuer prefix, the actual selected rows have an
analytical table-and-family coupling. The table witness is sampled in the
same row experiment and is not an arbitrary post hoc hash function. -/
theorem registeredKeyedStage_annotatedRows (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (S T U V : Nat) (fitI : limbs*base.transfer.reps ≤ 65536)
    (st : KStage × Cache) (seen : st ∈ support
      (runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys) (fun _ => none)))
    (k : I.K) (ctx : Ctx) (n : Nonce)
    (prepared : st.1.1.1.1 = some ((k,ctx),n)) :
    registeredEvidenceAfterKeyed base I v parsed req source schema wallet encode keys p S T U V st.1 =
      (fun rows => (registeredEvidence base I schema p ctx n st.1.1.1.2 rows).map (Prod.mk k)) <$>
        (registeredRawRows base I v parsed req source keys p ctx.issuerKey (encode n).val
          (wallet ctx.walletState n) S T U V st.1.1.2 st.1.2) ∧
    ∃ ks : Finset ByteArray,
      (Prod.snd <$> annotatedRows base I v parsed req source p ctx.issuerKey (encode n).val
        st.1.1.1.2 ks keys (wallet ctx.walletState n) st.1.1.2 st.1.2 S T U V) =ᵈ
      Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredRawRows base I v parsed req source keys p ctx.issuerKey (encode n).val
          (wallet ctx.walletState n) S T U V st.1.1.2 st.1.2) st.2 := by
  constructor
  · simp [registeredEvidenceAfterKeyed, prepared]
  have live := registeredSearchSetupRawKeyed_live base I schema choose pre keys st seen
  exact annotatedRows_physical base I v parsed req source p ctx.issuerKey (encode n).val
    st.1.1.1.2 keys (wallet ctx.walletState n) st.1.1.2 st.1.2
    st.2 (fun i => live.pool i) (fun x => live.base x) fitI

/-- The complement of T1/T2 is exactly the freshness side of the supported
picked-issuance extractor at a checked oldest row. -/
theorem registeredNonexception_fresh (p : Profile)
    (check : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)
    (S T U V : Nat) (reads : List PrefixHashRead) (H : ByteArray → BindingDigest)
    (rows : List Row) (org : Row) (c : Center)
    (a : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps)
    (last : rows.getLast? = some org) (center : rowCenter base org = some c)
    (parsedObs : org.1.parsed = some a) (admit : check a = true)
    (clear : ¬ rowsSearchExceptional base p check (PrefixHashRead.shakeRootAt reads)
      (fun x => PrefixHashRead.shaAt x reads) H rows S T U V) :
    PrefixHashRead.shakeRootAt reads c.binding = none ∧
    (∀ (j : Fin limbs) (t : Fin base.transfer.reps),
      PrefixHashRead.shaAt (transferAddress c.binding j t) reads = none) ∧
    (∀ r : Option (PARoles p), let k := r.map (scheduledRound p)
      PrefixHashRead.shaAt (firstAddress H (roleInput k c.binding) (roleDST k)) reads = none) ∧
    PrefixHashRead.shaAt (blockKey c.bbsSeed.val 1 bbsTag) reads = none ∧
    ¬ rowsFieldCollision base p H c a rows S T U V := by
  have deny (bad) : False := clear ⟨org,c,a,last,center,parsedObs,admit,bad⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · by_contra h
    exact deny (.inl h)
  · intro j t
    by_contra h
    exact deny (.inr (.inl ⟨j,t,h⟩))
  · intro r
    by_contra h
    exact deny (.inr (.inr (.inl ⟨r,h⟩)))
  · by_contra h
    exact deny (.inr (.inr (.inr (.inl h))))
  · intro h
    exact deny (.inr (.inr (.inr (.inr h))))

end DeviceBinding.AnonymousEnrollment.Search
