-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredKeyedAnnotatedReach
import DeviceBinding.AnonymousSearchReturnedFamily

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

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

/-- A successful keyed evidence output has a reached keyed prefix and a
suffix output under the very cache produced by that prefix. -/
theorem registeredEvidenceKeyedRun_reachedPrefix (p : Profile) (S T U V : Nat)
    (k : I.K) (e : RegisteredEvidence schema base I.PK Nonce honest controlled)
    (hit : some (k,e) ∈ support
      (registeredEvidenceKeyedRun base I v parsed req source schema choose pre wallet encode p S T U V)) :
    ∃ keys ∈ support (sampleHonestKeys honest),
      ∃ st ∈ support (runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys)
        (fun _ => none)),
        some (k,e) ∈ support (Signing.Table.run (fun _ => $ᵗ BindingDigest)
          (registeredEvidenceAfterKeyed base I v parsed req source schema wallet encode keys p S T U V st.1)
          st.2) := by
  unfold registeredEvidenceKeyedRun at hit
  rw [mem_support_bind_iff] at hit
  obtain ⟨keys,keysHit,rest⟩ := hit
  change some (k,e) ∈ support (Prod.fst <$> runPublic
    (registeredSearchSetupRawKeyed base I schema choose pre keys >>=
      registeredEvidenceAfterKeyed base I v parsed req source schema wallet encode keys p S T U V)
    (fun _ => none)) at rest
  rw [rawRun_bind,support_map] at rest
  obtain ⟨⟨out,cache⟩,joined,eq⟩ := rest
  rw [mem_support_bind_iff] at joined
  obtain ⟨st,seen,suffix⟩ := joined
  refine ⟨keys,keysHit,st,seen,?_⟩
  change some (k,e) ∈ support (Prod.fst <$> runPublic
    (registeredEvidenceAfterKeyed base I v parsed req source schema wallet encode keys p S T U V st.1) st.2)
  rw [support_map]
  exact ⟨(out,cache),suffix,eq⟩


/-- A successful keyed suffix output comes from an actual raw row draw and
 the exact registeredEvidence constructor at the sampled nonce. -/
theorem registeredEvidenceAfterKeyed_reachedRows (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (S T U V : Nat) (st : KStage × Cache)
    (k : I.K) (e : RegisteredEvidence schema base I.PK Nonce honest controlled)
    (hit : some (k,e) ∈ support (Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (registeredEvidenceAfterKeyed base I v parsed req source schema wallet encode keys p S T U V st.1)
      st.2)) :
    ∃ (ctx : Ctx) (n : Nonce) (rows : List Row),
      st.1.1.1.1 = some ((k,ctx),n) ∧
      rows ∈ support (Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredRawRows base I v parsed req source keys p ctx.issuerKey (encode n).val
          (wallet ctx.walletState n) S T U V st.1.1.2 st.1.2) st.2) ∧
      registeredEvidence base I schema p ctx n st.1.1.1.2 rows = some e := by
  cases prep : st.1.1.1.1 with
  | none =>
    simp [registeredEvidenceAfterKeyed,prep,Signing.Table.run] at hit
  | some item =>
    rcases item with ⟨⟨k0,ctx⟩,n⟩
    simp only [registeredEvidenceAfterKeyed,prep,Signing.Table.run] at hit
    change some (k,e) ∈ support (Prod.fst <$> runPublic
      ((fun rows => (registeredEvidence base I schema p ctx n st.1.1.1.2 rows).map (Prod.mk k0)) <$>
        registeredRawRows base I v parsed req source keys p ctx.issuerKey (encode n).val
          (wallet ctx.walletState n) S T U V st.1.1.2 st.1.2) st.2) at hit
    rw [rawRun_map,Functor.map_map,support_map] at hit
    obtain ⟨⟨rows,cache⟩,rawHit,result⟩ := hit
    have rowHit : rows ∈ support (Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredRawRows base I v parsed req source keys p ctx.issuerKey (encode n).val
          (wallet ctx.walletState n) S T U V st.1.1.2 st.1.2) st.2) := by
      change rows ∈ support (Prod.fst <$> runPublic _ st.2)
      rw [support_map]
      exact ⟨(rows,cache),rawHit,rfl⟩
    simp only at result
    cases hE : registeredEvidence base I schema p ctx n st.1.1.1.2 rows with
    | none => simp [hE] at result
    | some e0 =>
      simp only [hE,Option.map_some,Option.some.injEq,Prod.mk.injEq] at result
      rcases result with ⟨rfl,rfl⟩
      exact ⟨ctx,n,rows,rfl,rowHit,hE⟩


/-- A successful keyed evidence output has one reached keyed prefix, one
actual raw-row draw, and the evidence constructor's exact result. -/
theorem registeredEvidenceKeyedRun_reachedRows (p : Profile) (S T U V : Nat)
    (k : I.K) (e : RegisteredEvidence schema base I.PK Nonce honest controlled)
    (hit : some (k,e) ∈ support
      (registeredEvidenceKeyedRun base I v parsed req source schema choose pre wallet encode p S T U V)) :
    ∃ keys ∈ support (sampleHonestKeys honest),
      ∃ st ∈ support (runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys)
        (fun _ => none)),
        ∃ (ctx : Ctx) (n : Nonce) (rows : List Row),
          st.1.1.1.1 = some ((k,ctx),n) ∧
          rows ∈ support (Signing.Table.run (fun _ => $ᵗ BindingDigest)
            (registeredRawRows base I v parsed req source keys p ctx.issuerKey (encode n).val
              (wallet ctx.walletState n) S T U V st.1.1.2 st.1.2) st.2) ∧
          registeredEvidence base I schema p ctx n st.1.1.1.2 rows = some e := by
  obtain ⟨keys,keysHit,st,stHit,suffixHit⟩ := registeredEvidenceKeyedRun_reachedPrefix
    base I v parsed req source schema choose pre wallet encode p S T U V k e hit
  obtain ⟨ctx,n,rows,prep,rowHit,evidenceEq⟩ := registeredEvidenceAfterKeyed_reachedRows
    base I v parsed req source schema wallet encode keys p S T U V st k e suffixHit
  exact ⟨keys,keysHit,st,stHit,ctx,n,rows,prep,rowHit,evidenceEq⟩


/-- The successful keyed evidence run exposes a sampled ordinary SHA table
for its exact returned rows, alongside the retained issuer key. -/
theorem registeredEvidenceKeyedRun_annotatedReach (p : Profile) (S T U V : Nat)
    (fitI : limbs*base.transfer.reps ≤ 65536)
    (k : I.K) (e : RegisteredEvidence schema base I.PK Nonce honest controlled)
    (hit : some (k,e) ∈ support
      (registeredEvidenceKeyedRun base I v parsed req source schema choose pre wallet encode p S T U V)) :
    ∃ keys ∈ support (sampleHonestKeys honest),
      ∃ st ∈ support (runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys)
        (fun _ => none)),
        ∃ (ctx : Ctx) (n : Nonce) (rows : List Row)
          (ks : Finset ByteArray) (H : ByteArray → BindingDigest),
          st.1.1.1.1 = some ((k,ctx),n) ∧
          registeredEvidence base I schema p ctx n st.1.1.1.2 rows = some e ∧
          (H,rows) ∈ support (annotatedRows base I v parsed req source p ctx.issuerKey (encode n).val
            st.1.1.1.2 ks keys (wallet ctx.walletState n) st.1.1.2 st.1.2 S T U V) := by
  obtain ⟨keys,keysHit,st,stHit,ctx,n,rows,prep,rowHit,evidenceEq⟩ :=
    registeredEvidenceKeyedRun_reachedRows base I v parsed req source schema choose pre wallet encode
      p S T U V k e hit
  obtain ⟨ks,H,annotatedHit⟩ := registeredKeyedStage_annotatedReach base I v parsed req source
    schema choose pre wallet encode keys p S T U V fitI st stHit k ctx n prep rows rowHit
  exact ⟨keys,keysHit,st,stHit,ctx,n,rows,ks,H,prep,evidenceEq,annotatedHit⟩

end DeviceBinding.AnonymousEnrollment.Search
