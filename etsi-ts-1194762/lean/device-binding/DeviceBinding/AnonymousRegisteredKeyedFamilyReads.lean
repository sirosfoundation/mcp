-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredKeyedFamilyReach
import DeviceBinding.AnonymousRegisteredOldestReads
import DeviceBinding.AnonymousSearchReturnedFamily

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting Rewinding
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

/-- The oldest row of the reached physical family is read at the same
ordinary SHA table H and SHAKE interpretation as the actual row experiment. -/
theorem supportedFamily_oldestReads (p : Profile) (S T U V : Nat)
    (ctx : Ctx) (n : Nonce) (reads : List PrefixHashRead)
    (H outside : ByteArray → BindingDigest)
    (x : PartnerCoins limbs base.transfer.reps T U V)
    (words : Fin S → Prefix128) (shake : ByteArray → Prefix128)
    (tab : Key honest → Reply)
    (family : PhysicalPhaseCoins limbs base.transfer.reps S T U V → Row)
    (tableEq : H = fillSHA (fun q => PrefixHashRead.shaAt q reads)
      (originalPartnerTable (fun q => PrefixHashRead.shaAt q reads) outside x))
    (supported : family ∈ support (fixedTape.eagerTable (fun y =>
      signedPass (phaseTable (fun q => PrefixHashRead.shaAt q reads) outside words y)
        tab (simulateQ (nativeAt shake) ((phase words y.2).wallet
          (registeredRow base I v parsed req source p ctx.issuerKey (encode n).val
            (wallet ctx.walletState n))))))) :
    ∃ sh, OriginalRowReads base I v parsed req source p ctx.issuerKey (encode n).val
      H sh (family (x,.inl ())) := by
  have wires := familyWires base I v parsed req source p ctx.issuerKey (encode n).val
    shake reads outside words tab (wallet ctx.walletState n) family supported x (.inl ())
  have originalTable : phaseTable (fun q => PrefixHashRead.shaAt q reads) outside words
      (x,.inl ()) = H :=
    (partnerSHA_original (fun q => PrefixHashRead.shaAt q reads) outside x).trans tableEq.symm
  rw [originalTable] at wires
  exact ⟨_,wires.1,wires.2.1,wires.2.2⟩

end DeviceBinding.AnonymousEnrollment.Search
