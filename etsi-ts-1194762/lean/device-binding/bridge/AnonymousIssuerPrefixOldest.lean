-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerPrefixLaw
import DeviceBinding.AnonymousRegisteredIssuerPhysicalPrefixGame

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open ConfiguredRawFamily RegisteredCurves CommonEvidence
open SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
open scoped Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

namespace JointRegistration

open IssuerReceipt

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
local notation "Captured" => Option (Ctx × Nonce) × List PrefixHashRead
local notation "Stage" => (Captured × LocalShakeCache) × Logs honest
local notation "Row" => LayoutRow base × WalletLog honest

theorem sampled_issuer (initial : Cache) (keys : Fin honest → EnrollmentSecret)
    (st : Stage × SharedShaXmd.Cache)
    (seen : st ∈ support (runPublic (registeredSearchSetupRaw base I schema choose pre keys (fun _ => []))
      initial))
    (ctx : Ctx) (n : Nonce) (prepared : st.1.1.1.1 = some (ctx,n)) :
    ∃ k ∈ support I.keyGen, ctx.issuerKey = I.pk k ∧ ctx.domain = I.dom (I.pk k) ∧
      ∀ row ∈ ctx.issued, row.record.domain = I.dom (I.pk k) := by
  let pub := honestPublicKey ∘ keys
  have raw : st.1 ∈ support (registeredSearchSetupRaw base I schema choose pre keys (fun _ => [])) :=
    reached_of_simulateQ_run _ _ _ (by simpa only [runPublic] using seen)
  have ports : st.1.1 ∈ support (registeredPrefixPortsRecorded I schema choose pre (Nonce := Nonce) pub) :=
    reached_of_simulateQ_run _ _ _ (by simpa only [registeredSearchSetupRaw, MultiUser.run] using raw)
  have stage : st.1.1.1 ∈ support (registeredSetupRecorded I schema choose pre (Nonce := Nonce) pub) :=
    reached_of_simulateQ _ _ (reached_of_simulateQ_run _ _ _ (reached_of_simulateQ _ _ ports))
  rw [registeredSetupRecorded, mem_support_bind_iff] at stage
  obtain ⟨⟨prepared',reads⟩,prefixSeen,after⟩ := stage
  have live : some ctx ∈ support (publicPrefix I schema choose pre pub) := by
    cases prepared' with
    | none =>
      simp only [support_pure, Set.mem_singleton_iff] at after
      have same := congrArg Prod.fst after
      rw [prepared] at same
      cases same
    | some prefixCtx =>
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at after
      obtain ⟨_,_,done⟩ := after
      have same := congrArg Prod.fst done
      rw [prepared] at same
      have equal : ctx = prefixCtx := (Prod.mk.inj (Option.some.inj same)).1
      subst prefixCtx
      rw [← recordPrefix_forget (publicPrefix I schema choose pre pub),support_map]
      exact ⟨(some ctx,reads),prefixSeen,rfl⟩
  rw [publicPrefix, mem_support_bind_iff] at live
  obtain ⟨ck,_,after⟩ := live
  cases hreg : register pub ck with
  | none => simp [hreg] at after
  | some registry =>
    simp only [hreg, mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Option.some.injEq] at after
    obtain ⟨key,keySeen,⟨state,issued⟩,issuedSeen,rfl⟩ := after
    exact ⟨key, mem_support_of_mem_support_liftComp MixedPublicReads _ _ keySeen, rfl, rfl,
      RegisteredIssuer.issueStep_domain I registry schema key
        (pre (I.pk key) registry.publicKey) [] (by simp) issuedSeen⟩

omit [SampleableType Nonce] in
private theorem physicalOldest_preserved (keys : Fin honest → EnrollmentSecret) (p : Profile)
    (pk : I.PK) (nonce : ByteArray) (client : OracleComp (WalletClient honest) ByteArray)
    (S T U V : Nat) (reads : List PrefixHashRead) (shake : LocalShakeCache) (logs : Logs honest)
    (initial : Cache) (agrees : PrefixCacheAgrees reads initial shake) (fitI : limbs*base.transfer.reps ≤ 65536)
    (rows : List Row) (o : Row) (oldest : rows.getLast? = some o)
    (reached : rows ∈ support (Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (registeredRawRows base I v parsed req source keys p pk nonce client S T U V shake logs) initial)) :
    ∃ H sh, Preserved reads H ∧ OriginalRowReads base I v parsed req source p pk nonce H sh o := by
  obtain ⟨ks,law⟩ := annotatedRows_physical base I v parsed req source p pk nonce reads keys client shake logs
    (S := S) (T := T) (U := U) (V := V) initial agrees.pool agrees.base fitI
  rw [← support_eq_of_evalDistEq law,support_map] at reached
  obtain ⟨⟨H,returned⟩,draw,rfl⟩ := reached
  obtain ⟨outside,x,words,sh,tab,F,_,fam,eq⟩ := annotatedRows_supportedFamily base I v parsed req source p keys pk nonce
    client shake logs reads ks H returned draw
  rw [eq,registeredSchedule_oldest] at oldest
  cases Option.some.inj oldest
  have wire := familyWires base I v parsed req source p pk nonce sh reads outside words tab client F fam x (.inl ())
  have same : phaseTable (fun q => PrefixHashRead.shaAt q reads) outside words (x,.inl ()) =
      fillSHA (fun q => PrefixHashRead.shaAt q reads)
        (originalPartnerTable (fun q => PrefixHashRead.shaAt q reads) outside x) :=
    partnerSHA_original (fun q => PrefixHashRead.shaAt q reads) outside x
  rw [same] at wire
  exact ⟨_,_,preserved_fill reads _,wire.1,wire.2.1,wire.2.2⟩

/-- Projection of the retained first row after setup on the original
public cache. The domain, digest and reader use a common full table. -/
theorem oldest_live (keys : Fin honest → EnrollmentSecret) (p : Profile) (S T U V : Nat)
    (root : BbsEphRequest limbs N L) (a : (Parameters × List PrefixHashRead) × Cache)
    (ha : a ∈ support (setupLaw root))
    (fitI : limbs*base.transfer.reps ≤ 65536) (rows : List Row) (o : Row)
    (selected : rows ∈ support (Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys (fun _ => []) >>=
        registeredSearchAfter base I v parsed req source schema wallet encode keys p S T U V) a.2))
    (oldest : rows.getLast? = some o) :
    ∃ k ∈ support I.keyGen, ∃ n H sh,
      a.1.1 = atTable root H ∧ OriginalRowReads base I v parsed req source p (I.pk k) (encode n).val H sh o := by
  obtain ⟨cache,_,same⟩ := setupLaw_live root a ha
  change rows ∈ support (Prod.fst <$> runPublic (_ >>= _) a.2) at selected
  rw [rawRun_bind,map_bind,mem_support_bind_iff] at selected
  obtain ⟨st,hs,hrows⟩ := selected
  have live := registered_live I schema choose pre (Nonce := Nonce) (honestPublicKey ∘ keys)
    keys (fun _ => []) a.1.2 a.2 cache hs
  rcases prep : st.1.1.1.1 with _ | ⟨ctx,n⟩
  · have stopped : registeredSearchAfter base I v parsed req source schema wallet encode keys p S T U V st.1 = pure [] := by
      simp [registeredSearchAfter,prep]
    rw [stopped] at hrows
    simp [runPublic,StateT.run_pure] at hrows
    subst rows
    cases oldest
  · have next : registeredSearchAfter base I v parsed req source schema wallet encode keys p S T U V st.1 =
        registeredRawRows base I v parsed req source keys p ctx.issuerKey (encode n).val (wallet ctx.walletState n) S T U V st.1.1.2 st.1.2 := by
      simp [registeredSearchAfter,prep]
    rw [next] at hrows
    obtain ⟨H,sh,pinned,h⟩ := physicalOldest_preserved base I v parsed req source keys p ctx.issuerKey (encode n).val
      (wallet ctx.walletState n) S T U V (st.1.1.1.2 ++ a.1.2) st.1.1.2 st.1.2 st.2 live.1 fitI rows o oldest hrows
    obtain ⟨k,hk,hpk,_⟩ := sampled_issuer base I schema choose pre a.2 keys st hs ctx n prep
    rw [hpk] at h
    refine ⟨k,hk,n,H,sh,same H ?_,h⟩
    intro m w prior
    apply pinned
    rw [← live.1.base]
    apply runPublic_extends _ _ _ hs
    rw [cache.base]
    exact prior

end JointRegistration
end
end DeviceBinding.AnonymousEnrollment.Search.Runtime
