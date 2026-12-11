-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredList
import DeviceBinding.AnonymousDigestRegistered
import DeviceBinding.AnonymousBaseByteForgery

/-! Native experiment for the selector-free registry. Registration, issuance and
the nonce are shared by every row. Each per-device history of the original is
computed from the oldest pass, before choosing a recovered enrollment. -/
namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon Rewinding
variable {honest controlled limbs coreCount L width : Nat} {State Nonce : Type} [SampleableType Nonce]

def byDevice (entries : WalletLog honest) : Logs honest := fun who =>
  entries.filterMap (fun x => if x.1.1 = who then some (x.1.2,x.2) else none)

theorem byDevice_advance (st : Signing.PassLog P256Scalar (SignRequest honest)) (who : Fin honest)
    (msg : ByteArray) (r : Option (Signing.Signature P256Scalar)) :
    byDevice (Signing.advanceLog st (who,msg) r).2 = (byDevice st.2).record who msg r := by
  funext k
  by_cases h : k = who
  · subst k
    cases r <;> simp [byDevice,Logs.record,Signing.advanceLog,List.filterMap_append]
  · have ne := Ne.symm h
    cases r <;> simp [byDevice,Logs.record,Signing.advanceLog,Function.update_of_ne h,ne,List.filterMap_append]

variable (base : BbsEphRequest limbs coreCount L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs coreCount L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (schema : Schema L width limbs)

structure RegisteredEvidence (schema : Schema L width limbs) (base : BbsEphRequest limbs coreCount L)
    (PK Nonce : Type) (honest controlled : Nat) where
  original : Original schema PK Nonce BlsG1 honest controlled
  preNonceReads : List PrefixHashRead
  rows : List (LayoutRow base × WalletLog honest)

noncomputable def registeredEvidence (p : Profile) (pre : PublicPrefix schema I.PK BlsG1 State honest controlled)
    (nonce : Nonce) (reads : List PrefixHashRead) (rows : List (LayoutRow base × WalletLog honest)) :
    Option (RegisteredEvidence schema base I.PK Nonce honest controlled) := do
  let row ← rows.getLast?
  let original := row.1.original
  pure ⟨⟨pre.registry,pre.issued,pre.issuerKey,pre.domain,p,nonce,original.wire,
    original.accepted,byDevice row.2⟩,reads,rows⟩

/-- Standalone client using just the public byte/SHA port and the enrolled
devices' native signing oracles. It returns the actual registered original,
its local signing history, and the complete row list used by the selector.
Private signing keys are parameters only of the experiment running this client. -/
noncomputable def registeredReplayClient
    (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
    (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
    (encodeNonce : Nonce → ByteArray) (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
    (p : Profile) (S T U V : Nat) (pub : Fin honest → PublicKey) :
    OracleComp (Ports honest) (Option (RegisteredEvidence schema base I.PK Nonce honest controlled)) := do
  let (ctx,shake) ← simulateQ (translatePort (replayAddress 0)) (localRun
    (registeredSetup (Nonce := Nonce) I schema choose pre pub) (fun _ => none))
  match ctx with
  | none => pure none
  | some (st,nonce,reads) =>
    let words ← liftComp ($ᵗ (Fin S → Prefix128)) (Ports honest)
    let z ← compiled (registeredRows base I v parsed req source p st.issuerKey (encodeNonce nonce)
      (wallet st.walletState nonce) S T U V words shake) (fun _ => none)
    pure (registeredEvidence base I schema p st nonce reads z.1.1)

omit [SampleableType Nonce] in
theorem registeredEvidence_oldest (p : Profile) (pre : PublicPrefix schema I.PK BlsG1 State honest controlled)
    (nonce : Nonce) (reads : List PrefixHashRead) (row : LayoutRow base × WalletLog honest)
    (later : List (LayoutRow base × WalletLog honest)) :
    registeredEvidence base I schema p pre nonce reads (later ++ [row]) =
      some ⟨⟨pre.registry,pre.issued,pre.issuerKey,pre.domain,p,nonce,row.1.original.wire,
        row.1.original.accepted,byDevice row.2⟩,reads,later ++ [row]⟩ := by
  simp [registeredEvidence]

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
