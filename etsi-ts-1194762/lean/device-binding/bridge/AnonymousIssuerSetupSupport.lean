-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerSetup

/-! Recover the issuer trace, when present, from the recorded pre-nonce
SHA replies. Physical replay extends that partial table. This establishes
the stronger consistency fact for actual oldest rows without asserting it
for every table satisfying the abstract reader equations. -/
namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open ConfiguredRawFamily RegisteredCurves CommonEvidence
open SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting

set_option maxRecDepth 10000
set_option maxHeartbeats 600000
variable {L limbs N honest controlled : Nat} {base : BbsEphRequest limbs N L}
variable {template : AnnexPresentationRequest} {State Nonce K GT : Type}
variable [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]

namespace IssuerReceipt

def Preserved (reads : List PrefixHashRead) (H : ByteArray → BindingDigest) : Prop :=
  ∀ key value, PrefixHashRead.shaAt key reads = some value → H key = value

theorem preserved_fill (reads : List PrefixHashRead) (other : ByteArray → BindingDigest) :
    Preserved reads (fillSHA (fun q => PrefixHashRead.shaAt q reads) other) := by
  intro key value seen
  simp [fillSHA,seen]

/-- Recover exactly the three issuer SHA calls from the registered
prefix. No missing answer is filled in using a later observation. -/
def capturedCalls (base : BbsEphRequest limbs N L) (reads : List PrefixHashRead) : Option VerifierReads.QueryLog := do
  let k0 := b0Key (bytes (configuredDomainPayload base)) issuerDomainTag
  let b0 ← PrefixHashRead.shaAt k0 reads
  let k1 := blockKey b0.val 1 issuerDomainTag
  let b1 ← PrefixHashRead.shaAt k1 reads
  let k2 := blockKey (b0.val ^^^ b1.val) 2 issuerDomainTag
  let b2 ← PrefixHashRead.shaAt k2 reads
  pure [⟨.inl k0,b0⟩,⟨.inl k1,b1⟩,⟨.inl k2,b2⟩]

def capture (base : BbsEphRequest limbs N L) (reads : List PrefixHashRead) : Option VerifierReadAlists :=
  (capturedCalls base reads).map verifierReadAlists

theorem capture_empty (base : BbsEphRequest limbs N L) : capture base [] = none := rfl

/-- All completions of the recorded history give the same physical
issuer transcript when capture succeeds. -/
theorem capture_rows {reads : List PrefixHashRead} {H : ByteArray → BindingDigest}
    {cells : VerifierReadAlists} (recorded : capture base reads = some cells) (kept : Preserved reads H) :
    cells = issuerSetupRows base H := by
  obtain ⟨calls,got,rfl⟩ := Option.map_eq_some_iff.mp recorded
  unfold issuerSetupRows
  apply congrArg verifierReadAlists
  simp only [capturedCalls,Option.bind_eq_bind,Option.bind_eq_some_iff] at got
  obtain ⟨b0,h0,more⟩ := got
  obtain ⟨b1,h1,more⟩ := more
  obtain ⟨b2,h2,res⟩ := more
  have width : issuerDomainTag.size ≤ 255 := by decide
  have initial := kept _ _ h0
  subst b0
  have first := kept _ _ h1
  subst b1
  have second := kept _ _ h2
  subst b2
  rw [fixedSourceXmdReadTrace,ite_eq_right (Nat.not_lt.mpr width)]
  exact (Option.some.inj res).symm

/-- This consistency fact also applies to the H returned by
`registeredEvidenceKeyedRun_supportedFamily`, whose defining equation
uses `fillSHA` on this same captured history. -/
theorem sharesSha_of_capture {reads : List PrefixHashRead} {H : ByteArray → BindingDigest}
    {cells : VerifierReadAlists} (recorded : capture base reads = some cells) (kept : Preserved reads H)
    (sh : ByteArray → Prefix128) {A : Type} (P : OracleComp VerifierReads A) :
    sharesSha cells (verifierReadTrace H sh P) = true := by
  rw [capture_rows recorded kept]
  exact sharesSha_issuerSetupRows base H sh P


section Rows
variable [SampleableType Nonce]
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

local notation "Row" => LayoutRow base × WalletLog honest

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

/-- Retain the actual sampled issuer key and the extension of the prefix
cache in the original registered replay game, starting with empty logs. -/
theorem oldest_preserved (p : Profile) (S T U V : Nat)
    (fitI : limbs*base.transfer.reps ≤ 65536) (rows : List Row) (o : Row)
    (reached : rows ∈ support (registeredReplayRowsGame base I v parsed req source schema choose pre wallet encode (fun _ => []) p S T U V))
    (oldest : rows.getLast? = some o) :
    ∃ keys ∈ support (sampleHonestKeys honest),
      ∃ st ∈ support (runPublic (registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys (fun _ => [])) (fun _ => none)),
      ∃ ctx n H sh, ∃ k ∈ support I.keyGen,
        st.1.1.1.1 = some (ctx,n) ∧ ctx.issuerKey = I.pk k ∧ ctx.domain = I.dom (I.pk k) ∧
        Preserved st.1.1.1.2 H ∧
        OriginalRowReads base I v parsed req source p ctx.issuerKey (encode n).val H sh o := by
  unfold registeredReplayRowsGame at reached
  rw [mem_support_bind_iff] at reached
  obtain ⟨keys,keysReached,selected⟩ := reached
  rw [registeredReplay_rows_raw] at selected
  change rows ∈ support (Prod.fst <$> runPublic (_ >>= _) (fun _ => none)) at selected
  rw [rawRun_bind,map_bind,mem_support_bind_iff] at selected
  obtain ⟨st,hs,hrows⟩ := selected
  have live := registeredPrefixPortsRecorded_live I schema choose pre (Nonce := Nonce) (honestPublicKey ∘ keys) keys (fun _ => []) hs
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
      (wallet ctx.walletState n) S T U V st.1.1.1.2 st.1.1.2 st.1.2 st.2 live.1 fitI rows o oldest hrows
    obtain ⟨k,sampled,selected,domain,_⟩ := anonymousSetup_sampledIssuer base I schema choose pre keys st hs ctx n prep
    exact ⟨keys,keysReached,st,hs,ctx,n,H,sh,k,sampled,prep,selected,domain,pinned,h⟩

omit [SampleableType Nonce] in
/-- The initial XMD frame and the two block counters are pairwise
distinct. Thus absence of pre-nonce queries cannot be hidden by
repeated lookups or by reads on the SHAKE port. -/
theorem capture_length {reads : List PrefixHashRead} {cells : VerifierReadAlists}
    (recorded : capture base reads = some cells) : 3 ≤ reads.length := by
  obtain ⟨calls,got,_⟩ := Option.map_eq_some_iff.mp recorded
  simp only [capturedCalls,Option.bind_eq_bind,Option.bind_eq_some_iff] at got
  obtain ⟨b0,h0,b1,h1,b2,h2,_⟩ := got
  let k0 := b0Key (bytes (configuredDomainPayload base)) issuerDomainTag
  let k1 := blockKey b0.val 1 issuerDomainTag
  let k2 := blockKey (b0.val ^^^ b1.val) 2 issuerDomainTag
  let rows : List PrefixHashRead := [.sha k0 b0,.sha k1 b1,.sha k2 b2]
  have sub : rows ⊆ reads := by
    intro q found
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with rfl | rfl | rfl
    · exact PrefixHashRead.shaAt_mem h0
    · exact PrefixHashRead.shaAt_mem h1
    · exact PrefixHashRead.shaAt_mem h2
  have unique : rows.Nodup := by
    simp [rows,k0,k1,k2,b0Key_ne_blockKey,blockKeys_round_ne]
  exact (unique.subperm sub).length_le

local notation "Ctx" => PublicPrefix schema I.PK BlsG1 State honest controlled
local notation "Stage" => (((Option (Ctx × Nonce) × List PrefixHashRead) × LocalShakeCache) × Logs honest)

/-- The three recorded setup calls must already fit in the actual
pre-nonce budget. The registered prefix has no separate issuer port
which silently contributes these reads. -/
theorem capturedSetup_budget (keys : Fin honest → EnrollmentSecret) (st : Stage × SharedShaXmd.Cache)
    (seen : st ∈ support (runPublic (registeredSearchSetupRaw base I schema choose pre keys (fun _ => []))
      (fun _ => none)))
    (qKeys qIssue : Nat)
    (keyBound : ∀ pub, IsQueryBoundP (choose pub) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue)
    {cells : VerifierReadAlists} (read : capture base st.1.1.1.2 = some cells) : 3 ≤ qKeys + qIssue := by
  let pub := honestPublicKey ∘ keys
  have raw : st.1 ∈ support (registeredSearchSetupRaw base I schema choose pre keys (fun _ => [])) :=
    reached_of_simulateQ_run _ _ _ (by simpa only [runPublic] using seen)
  have ports : st.1.1 ∈ support (registeredPrefixPortsRecorded I schema choose pre (Nonce := Nonce) pub) :=
    reached_of_simulateQ_run _ _ _ (by simpa only [registeredSearchSetupRaw, MultiUser.run] using raw)
  have stage : st.1.1.1 ∈ support (registeredSetupRecorded I schema choose pre (Nonce := Nonce) pub) :=
    reached_of_simulateQ _ _ (reached_of_simulateQ_run _ _ _ (reached_of_simulateQ _ _ ports))
  rw [registeredSetupRecorded,mem_support_bind_iff] at stage
  obtain ⟨⟨prepared,reads⟩,prefixSeen,after⟩ := stage
  have budget := publicPrefix_budget I schema choose pre pub qKeys qIssue (keyBound pub) issueBound
  have bound : reads.length ≤ qKeys + qIssue := recordPrefix_length _ _ budget prefixSeen
  have same : st.1.1.1.2 = reads := by
    cases prepared with
    | none =>
      simp only [support_pure,Set.mem_singleton_iff] at after
      exact congrArg Prod.snd after
    | some ctx =>
      simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at after
      obtain ⟨_,_,result⟩ := after
      exact congrArg Prod.snd result
  rw [same] at read
  exact (capture_length base read).trans bound

end Rows

end IssuerReceipt

section SearchBound
open ConfiguredRawFamily Signing.ReplayAuxiliary
set_option quotPrecheck false
set_option maxHeartbeats 2000000
variable (family : ConfiguredRawFamily base template Nonce K GT)
variable (issuer : ConfiguredBbsPublicKey (base.issuerSetup family.bp2)) (point : issuer.point = base.issuer)
variable (other : Fin 2 → ScalarVerifierPort (SelectedOutput base))
variable (plugins : (i : Fin 2) → ScalarPluginPort (other i) base.pedersen)
variable (ok : SelectedOutput base → Bool)
local notation "I" => family.issuerModel
local notation "VR" => verifier base family.pairing family.bp2 family.keyGen family.key family.sign issuer point family.nondegenerate other plugins ok
local notation "PT" => parsedTail base family.pairing family.bp2 family.keyGen family.key family.sign issuer point family.nondegenerate other plugins ok
variable (p : Profile)
variable (configs : List FullEnvelopeCredentialConfig)
variable (plan : ByteArray → List (List ByteArray))
variable [SampleableType Nonce]
variable (schema : Schema L base.transfer.bx limbs)
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : family.issuerModel.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
variable (req : Profile → family.issuerModel.PK → ByteArray → AnnexPresentationRequest)
variable (read : Profile → family.issuerModel.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option ByteArray))
local notation "full" => fullEnvelope base configs plan read
local notation "runRows" => registeredReplayRowsGame base I VR PT req full schema choose pre wallet family.nonce
local notation "Row" => LayoutRow base × WalletLog honest

/-- For the actual registered replay rows, a receipt extracted from
the pre-nonce log removes the separate history-consistency premise.
Successful capture and provisioning are explicit assumptions about
the chosen setup. The search event, costs and probabilities are unchanged. -/
theorem acceptedOriginal_capturedIssuer_missingPartners_le
    (valid : base.transfer.Valid) (binding : family.OriginalSourceBinding (profile := p) configs
      (primitives base family.pairing family.bp2 base.issuer))
    (S T U V : Nat) (fitI : limbs*base.transfer.reps ≤ 65536)
    (inj : Function.Injective family.nonce)
    (nonceMap : ∀ (mode : Profile) pk n, (req mode pk (family.nonceBytes n)).nonce = family.nonceBytes n)
    (request : ∀ pk n, req p pk (family.nonceBytes n) = template.atNonce (family.nonce n))
    (provisioned : ∀ keys ∈ support (sampleHonestKeys honest),
      ∀ st ∈ support (runPublic (registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys
        (fun _ => [])) (fun _ => none)),
      ∀ ctx n, st.1.1.1.1 = some (ctx,n) → ctx.issuerKey = issuer →
      ∀ k ∈ support family.keyGen, ctx.issuerKey = family.issuerModel.pk k →
      ∃ cells, IssuerReceipt.capture base st.1.1.1.2 = some cells ∧ IssuerReceipt.confirms cells (family.key k) = true)
    (attrs : List RegisteredSourceDeviceAttribute)
    (emit : family.issuerModel.PK → ByteArray → ByteArray → VerifierReadAlists → Acl2ExportValue)
    (staged : ∀ pk n wire, read p pk (family.nonceBytes n) wire =
      (registeredStagedAcl2Export (family.registration.atNonce (family.nonce n)) attrs wire
        (emit pk (family.nonceBytes n) wire)).readTarget DecodedOriginalExport.target)
    (bls : CommonEvidence.Value → Option BlsG1)
    (checked : ∀ keys ∈ support (sampleHonestKeys honest),
      ∀ st ∈ support (runPublic (registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys
        (fun _ => [])) (fun _ => none)),
      ∀ ctx n, st.1.1.1.1 = some (ctx,n) → ∀ H sh (o : Row), IssuerReceipt.Preserved st.1.1.1.2 H →
      OriginalRowReads base I VR PT req full p ctx.issuerKey (family.nonceBytes n) H sh o → o.1.original.accepted.isSome →
      ∀ msg, evalVerifierReads H sh (read p ctx.issuerKey (family.nonceBytes n) o.1.original.wire) = some msg →
      ∃ input, CommonEvidence.check bls binding ctx.issuerKey n
        (o.1.original.wire, publishedRowsAt plan H sh o.1.original.wire) H sh
        (read p ctx.issuerKey (family.nonceBytes n) o.1.original.wire) input = some msg)
    (qKeys qIssue h s r ht hx hb hs : Nat)
    (keyBound : ∀ pub, IsQueryBoundP (choose pub) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ pk n wire, IsQueryBoundP (full p pk (family.nonceBytes n) wire) (fun _ => True) r)
    (ν : ENNReal) (mass : ∀ n : Nonce, Pr{let x ← $ᵗ Nonce}[x = n] ≤ ν) :
    let qPre := qKeys + qIssue
    let qOriginal := 3*h + s + r + 3 + fieldRoleCount p
    let Q := qPre + registeredSearchRowsSHA base p S T U V h s r + registeredFieldB0Extra p U
    Pr{let rows ← runRows (fun _ => []) p S T U V}[
      acceptedMissingPartners base p (valid.challengeMax.trans (by decide : 128 ≤ 256))
        (publicAdmission base family.pairing family.bp2 p valid) S T U V rows] ≤
      registeredSearchSamplingLoss base p (3*h+s) (r+registeredSearchNativeReadCap base p) (h+2*r+1) ht hx hb hs S T U V +
      ((qPre : ENNReal) * ν + ((qPre : ENNReal) * ν + (qOriginal : ENNReal) * (((9*qPre : Nat) : ENNReal) / (2^256 : ENNReal)))) +
      ((Q * (Q - 1) / 2 : Nat) : ENNReal) * (2 * (2^256 : ENNReal)⁻¹) := by
  apply registeredAcceptedMissingPartners_le base I VR PT req full schema choose pre wallet family.nonce (fun _ => []) p
    (valid.challengeMax.trans (by decide : 128 ≤ 256)) fitI _ S T U V (readDeviceTail base)
    (nativeCenterAddresses base family.pairing family.bp2 family.keyGen family.key family.sign issuer point family.nondegenerate other plugins ok req)
    inj nonceMap family.pairing family.bp2 qKeys qIssue h s r ht hx hb hs keyBound issueBound walletBound signBound sourceBound _ ν mass
  intro rows reached o old accepted
  obtain ⟨keys,hk,st,stage,ctx,n,H,sh,k,sampled,setup,draw,_,kept,facts⟩ :=
    IssuerReceipt.oldest_preserved base I VR PT req full schema choose pre wallet family.nonce
      p S T U V fitI rows o reached old
  obtain ⟨msg,hit⟩ := anonymousOriginal_readTarget family issuer point other plugins ok
    p n ctx.issuerKey configs plan req read H sh o facts accepted
  obtain ⟨input,ordinary⟩ := checked keys hk st stage ctx n setup H sh o kept facts accepted msg hit
  have installed := IssuerReceipt.installed family issuer point
  have selected := (anonymousSetup_checkedIssuer schema choose pre issuer point issuer.domain.val installed
    keys st stage ctx n setup ordinary).2.1
  obtain ⟨cells,captured,confirmed⟩ := provisioned keys hk st stage ctx n setup selected k sampled draw
  have shared := IssuerReceipt.sharesSha_of_capture captured kept sh
    (read p ctx.issuerKey (family.nonceBytes n) o.1.original.wire)
  have acquired : fixedSourceXmdReadTrace H (bytes (configuredDomainPayload base)) issuerDomainTag ⊆
      verifierReadTrace H sh (read p ctx.issuerKey (family.nonceBytes n) o.1.original.wire) := by
    rw [staged] at hit ⊢
    exact anonymousStaged_issuerTrace _ _ _ _ hit
  have guarded := IssuerReceipt.guarded k cells draw confirmed ordinary shared acquired
  have canonical : ctx.issuerKey.domain.val = issuer.domain.val := congrArg (fun key => key.domain.val) selected
  rw [canonical] at guarded
  obtain ⟨domainRead,_,_,sourceProj⟩ := CommonEvidence.checkWithDomain_source guarded
  refine retainedOriginal_isSearchCenter family issuer point other plugins ok p n ctx.issuerKey configs plan binding req read
    valid issuer.domain.val installed H sh o domainRead (request ctx.issuerKey n) ?_
    facts.original facts.parsedResult facts.center accepted
  intro target htarget
  cases Option.some.inj (htarget.symm.trans hit)
  exact sourceProj

end SearchBound

end DeviceBinding.AnonymousEnrollment.Search.Runtime
