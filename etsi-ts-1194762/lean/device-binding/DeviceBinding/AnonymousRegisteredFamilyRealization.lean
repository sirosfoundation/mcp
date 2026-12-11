-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousEagerFamilySlice
import DeviceBinding.AnonymousRegisteredRowEvaluation

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon Rewinding
open SharedShaReplay.ShakeFork (TapeState deterministicTape eagerTable_fixedEnvironment)
variable {honest limbs coreCount L : Nat} {A X : Type}
variable (base : BbsEphRequest limbs coreCount L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs coreCount L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
local notation "PassState" => Signing.PassLog P256Scalar (SignRequest honest)

def ReplayPass.shakeAt (shake : ByteArray → Prefix128) : ReplayPass limbs → ByteArray → Prefix128
  | .shake addr word => Function.update shake addr word
  | _ => shake

private theorem updateWallet (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (addr : ByteArray) (word : Prefix128) (tab : Key honest → Reply) (P : OracleComp (WalletClient honest) A)
    (st : PassState) :
    (simulateQ (walletFixed sha shake tab) (simulateQ (Search.shakeStep addr word) P)).run st =
    (simulateQ (walletFixed sha (Function.update shake addr word) tab) P).run st := by
  induction P using OracleComp.inductionOn generalizing st with
  | pure _ => rfl
  | query_bind q next ih =>
    simp only [simulateQ_bind,StateT.run_bind,simulateQ_spec_query]
    rcases q with (a | (b | m))
    · simp [Search.shakeStep,walletFixed,ih]
    · cases b <;> simp [Search.shakeStep,walletFixed,Search.answersAt,ih]
    · by_cases eq : m = addr
      · subst m
        simp [Search.shakeStep,walletFixed,Search.answersAt,StateT.run]
        exact ih word st
      · simp [Search.shakeStep,eq,walletFixed,Search.answersAt,Function.update_of_ne,ih]

private theorem atPass (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (tab : Key honest → Reply)
    (pass : ReplayPass limbs) (P : OracleComp (WalletClient honest) A) (st : PassState) :
    (simulateQ (signed sha tab) (simulateQ (nativeAt shake) (pass.wallet P))).run st =
      (simulateQ (walletFixed sha (pass.shakeAt shake) tab) P).run st := by
  rw [← fixed_native]
  cases pass with
  | shake addr word => exact updateWallet sha shake addr word tab P st
  | original => rfl
  | auxiliary _ _ _ => rfl
  | bbsSeed _ _ => rfl

/-- Each returned registered row and its logical signing log are a deterministic
function of one common private tape, even across different SHA worlds and both
kinds of public-oracle replay. The formula evaluates the actual wallet only
once per row and computes all retained evidence on its resulting wire. -/
theorem registeredFamily_realized [Finite X] (tables : X → ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (pass : X → ReplayPass limbs) (tab : Key honest → Reply)
    (p : Profile) (pk : I.PK) (nonce : ByteArray) (wallet : OracleComp (WalletClient honest) ByteArray)
    (F : X → LayoutRow base × WalletLog honest)
    (hf : F ∈ support (fixedTape.eagerTable (fun x =>
      signedPass (tables x) tab (simulateQ (nativeAt shake)
        ((pass x).wallet (registeredRow base I v parsed req source p pk nonce wallet)))))) :
    ∃ tape : TapeState, ∀ x,
      let shake' := (pass x).shakeAt shake
      let emitted := ((simulateQ (r := StateM TapeState) deterministicTape
        ((simulateQ (walletFixed (tables x) shake' tab) wallet).run (0,[]))).run tape).1
      F x = (registeredAt base I v parsed req source (tables x) shake' p pk nonce emitted.1, emitted.2.2) := by
  obtain ⟨world,law⟩ := eagerTable_fixedEnvironment _ F hf
  refine ⟨(world,fixedTape.begin),fun x => ?_⟩
  have h := law x
  simp only [signedPass,atPass,registered_fixed,Functor.map_map,simulateQ_map,StateT.run_map] at h
  exact h.symm

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
