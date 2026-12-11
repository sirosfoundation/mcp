-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredIssuerDomains
import DeviceBinding.AnonymousRegisteredKeyedPhysicalRows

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

/-- On the original keyed prefix, every retained issued row has the sampled issuer domain. -/
theorem publicPrefixKeyed_domains (pub : Fin honest → PublicKey)
    (out : Option (I.K × Ctx))
    (seen : out ∈ support (publicPrefixKeyed I schema choose pre pub))
    (k : I.K) (ctx : Ctx) (selected : out = some (k,ctx)) :
    ctx.domain = I.dom (I.pk k) ∧
      ∀ row ∈ ctx.issued, row.record.domain = I.dom (I.pk k) := by
  unfold publicPrefixKeyed at seen
  rw [mem_support_bind_iff] at seen
  obtain ⟨controlledKeys,_,seen⟩ := seen
  cases h : register pub controlledKeys with
  | none =>
    simp only [h, support_pure, Set.mem_singleton_iff] at seen
    rw [selected] at seen
    cases seen
  | some registry =>
    simp only [h, mem_support_bind_iff] at seen
    obtain ⟨key,_,⟨state,issued⟩,issueSeen,done⟩ := seen
    simp only [support_pure, Set.mem_singleton_iff] at done
    rw [selected] at done
    injection done with pair
    obtain ⟨rfl,rfl⟩ := pair
    exact ⟨rfl,RegisteredIssuer.issueStep_domain I registry schema k
      (pre (I.pk k) registry.publicKey) [] (by simp) issueSeen⟩

/-- Domain invariant lifted through the exact keyed raw prefix output. -/
theorem registeredSearchSetupRawKeyed_domains (keys : Fin honest → EnrollmentSecret)
    (st : KStage × Cache)
    (seen : st ∈ support (runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys)
      (fun _ => none)))
    (k : I.K) (ctx : Ctx) (n : Nonce)
    (prepared : st.1.1.1.1 = some ((k,ctx),n)) : ctx.domain = I.dom (I.pk k) ∧
      ∀ row ∈ ctx.issued, row.record.domain = I.dom (I.pk k) := by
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
    exact publicPrefixKeyed_domains base I schema choose pre (honestPublicKey ∘ keys)
      (some (k,ctx)) sourceSeen k ctx rfl

end DeviceBinding.AnonymousEnrollment.Search
