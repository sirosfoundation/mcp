-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredFamilyRealization
import DeviceBinding.AnonymousSearchParsedBudget

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon Rewinding
open SharedShaReplay.ShakeFork (TapeState deterministicTape)
variable {honest limbs coreCount L : Nat} {X : Type}
variable (base : BbsEphRequest limbs coreCount L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs coreCount L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))

/-- The scored projection of every native row equals the exact raw search program
used in the line bound. The tape is chosen before the world and fork index. -/
theorem registeredFamily_parsed [Finite X] (tables : X → ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (pass : X → ReplayPass limbs) (tab : Key honest → Reply)
    (p : Profile) (pk : I.PK) (nonce : ByteArray) (wallet : OracleComp (WalletClient honest) ByteArray)
    (F : X → LayoutRow base × WalletLog honest)
    (hf : F ∈ support (fixedTape.eagerTable (fun x =>
      signedPass (tables x) tab (simulateQ (nativeAt shake)
        ((pass x).wallet (registeredRow base I v parsed req source p pk nonce wallet)))))) :
    ∃ tape : TapeState, ∀ x,
      let shake' := (pass x).shakeAt shake
      let raw := Search.signedRaw (Search.tableReplies tab) (simulateQ (nativeAt shake') wallet) tape 0
      let wire := Search.runAt raw (tables x)
      (F x).1 = registeredAt base I v parsed req source (tables x) shake' p pk nonce wire ∧
        (F x).1.parsed = Search.runAt (Search.registeredRaw base I v parsed req source p pk nonce shake' raw) (tables x) := by
  obtain ⟨tape,law⟩ := registeredFamily_realized base I v parsed req source tables shake pass tab p pk nonce wallet F hf
  refine ⟨tape, fun x => ?_⟩
  let shake' := (pass x).shakeAt shake
  have wire := Search.signedRaw_exact (tables x) tab (simulateQ (nativeAt shake') wallet) tape (0,[])
  rw [← fixed_native] at wire
  rw [law x]
  dsimp only [Prod.fst]
  change _ = _ ∧ _ = _
  rw [Search.registeredRaw_read]
  constructor <;> rw [show Search.runAt _ (tables x) = _ from wire]
  rfl

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
