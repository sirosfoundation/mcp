-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredSearchRowsLaw
import DeviceBinding.AnonymousSearchReturnedFamily

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open SharedShaReplay.ShakeFork
open SharedShaReplay.ShakeFork.Counting
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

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
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps
local notation "Report" => List Row × Bool × Bool

/-- Actual registered reader equations for one row at a common pair of
public tables, including the original SHA digest on the returned message. -/
structure OriginalRowReads (p : Profile) (pk : I.PK) (nonce : ByteArray)
    (H : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (o : Row) : Prop where
  original : o.1.original.accepted = retainedReadAt
    (encodedRegisteredReader base I (fun x : ByteArray => x) req source) H sh p pk nonce o.1.original.wire
  parsedResult : o.1.parsed = evalVerifierReads H sh (MultiUser.parsedReadback base req source I v parsed p pk nonce o.1.original.wire)
  center : o.1.forkCenter = o.1.parsed.map fun b => ⟨b.binding,H (bbsB0Address base.pedersen v b)⟩

omit [SampleableType Nonce] in
theorem physicalOldest_reads (keys : Fin honest → EnrollmentSecret) (p : Profile)
    (pk : I.PK) (nonce : ByteArray) (client : OracleComp (WalletClient honest) ByteArray)
    (S T U V : Nat) (reads : List PrefixHashRead) (shake : LocalShakeCache) (logs : Logs honest)
    (initial : Cache) (agrees : PrefixCacheAgrees reads initial shake) (fitI : limbs*base.transfer.reps ≤ 65536)
    (rows : List Row) (o : Row) (oldest : rows.getLast? = some o)
    (reached : rows ∈ support (Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (registeredRawRows base I v parsed req source keys p pk nonce client S T U V shake logs) initial)) :
    ∃ H sh, OriginalRowReads base I v parsed req source p pk nonce H sh o := by
  obtain ⟨ks,law⟩ := annotatedRows_physical base I v parsed req source p pk nonce reads keys client shake logs
    (S := S) (T := T) (U := U) (V := V) initial agrees.pool agrees.base fitI
  rw [← support_eq_of_evalDistEq law,support_map] at reached
  obtain ⟨⟨H,returned⟩,draw,rfl⟩ := reached
  obtain ⟨outside,x,words,sh,tab,F,_,fam,eq⟩ := annotatedRows_supportedFamily base I v parsed req source p keys pk nonce
    client shake logs reads ks H returned draw
  rw [eq,registeredSchedule_oldest] at oldest
  cases Option.some.inj oldest
  have wire := familyWires base I v parsed req source p pk nonce sh reads outside words tab client F fam x (.inl ())
  exact ⟨_,_,wire.1,wire.2.1,wire.2.2⟩

/-- After adaptive registration, the oldest row actually returned to the
accountability client has the three reader facts at the same sampled nonce,
issuer key, and hash tables. Registration abort cannot contribute a row. -/
theorem registeredReplayRowsGame_oldestReads (logs : Logs honest) (p : Profile) (S T U V : Nat)
    (fitI : limbs*base.transfer.reps ≤ 65536) (rows : List Row) (o : Row)
    (reached : rows ∈ support (registeredReplayRowsGame base I v parsed req source schema choose pre wallet encode logs p S T U V))
    (oldest : rows.getLast? = some o) :
    ∃ keys ∈ support (sampleHonestKeys honest),
      ∃ st ∈ support (runPublic (registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys logs) (fun _ => none)),
      ∃ ctx n H sh, st.1.1.1.1 = some (ctx,n) ∧
        OriginalRowReads base I v parsed req source p ctx.issuerKey (encode n).val H sh o := by
  unfold registeredReplayRowsGame at reached
  rw [mem_support_bind_iff] at reached
  obtain ⟨keys,keysReached,selected⟩ := reached
  rw [registeredReplay_rows_raw] at selected
  change rows ∈ support (Prod.fst <$> runPublic (_ >>= _) (fun _ => none)) at selected
  rw [rawRun_bind,map_bind,mem_support_bind_iff] at selected
  obtain ⟨st,hs,hrows⟩ := selected
  have live := registeredPrefixPortsRecorded_live I schema choose pre (Nonce := Nonce) (honestPublicKey ∘ keys) keys logs hs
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
    obtain ⟨H,sh,h⟩ := physicalOldest_reads base I v parsed req source keys p ctx.issuerKey (encode n).val
      (wallet ctx.walletState n) S T U V st.1.1.1.2 st.1.1.2 st.1.2 st.2 live.1 fitI rows o oldest hrows
    exact ⟨keys,keysReached,st,hs,ctx,n,H,sh,prep,h⟩

end DeviceBinding.AnonymousEnrollment.Search
