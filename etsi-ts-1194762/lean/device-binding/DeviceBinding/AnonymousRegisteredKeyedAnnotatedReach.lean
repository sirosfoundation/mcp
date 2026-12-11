-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredKeyedPhysicalRows
import DeviceBinding.AnonymousSearchReturnedFamily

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

/-- A row reached after the keyed prefix comes with a table from the same
annotated row law. Its table is not chosen after observing an unrelated run. -/
theorem registeredKeyedStage_annotatedReach (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (S T U V : Nat) (fitI : limbs*base.transfer.reps ≤ 65536)
    (st : KStage × Cache) (seen : st ∈ support
      (runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys) (fun _ => none)))
    (k : I.K) (ctx : Ctx) (n : Nonce)
    (prepared : st.1.1.1.1 = some ((k,ctx),n)) (rows : List Row)
    (rowHit : rows ∈ support (Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (registeredRawRows base I v parsed req source keys p ctx.issuerKey (encode n).val
        (wallet ctx.walletState n) S T U V st.1.1.2 st.1.2) st.2)) :
    ∃ (ks : Finset ByteArray) (H : ByteArray → BindingDigest),
      (H,rows) ∈ support (annotatedRows base I v parsed req source p ctx.issuerKey (encode n).val
        st.1.1.1.2 ks keys (wallet ctx.walletState n) st.1.1.2 st.1.2 S T U V) := by
  obtain ⟨ks,law⟩ := (registeredKeyedStage_annotatedRows base I v parsed req source schema
    choose pre wallet encode keys p S T U V fitI st seen k ctx n prepared).2
  have mapped : rows ∈ support (Prod.snd <$> annotatedRows base I v parsed req source
      p ctx.issuerKey (encode n).val st.1.1.1.2 ks keys (wallet ctx.walletState n)
      st.1.1.2 st.1.2 S T U V) := by
    rw [support_eq_of_evalDistEq law]
    exact rowHit
  rw [support_map] at mapped
  obtain ⟨⟨H,rows'⟩,hit,rfl⟩ := mapped
  exact ⟨ks,H,hit⟩

end DeviceBinding.AnonymousEnrollment.Search
