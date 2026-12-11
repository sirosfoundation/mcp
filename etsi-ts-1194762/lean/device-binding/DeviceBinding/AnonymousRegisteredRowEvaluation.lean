-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredReplayRows
import DeviceBinding.AnonymousRawFamily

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

private theorem read_fixed (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (tab : Key honest → Reply)
    (P : OracleComp VerifierReads A) (st : PassState) :
    (simulateQ (walletFixed sha shake tab) (simulateQ Search.verifierPort P)).run st =
      pure (evalVerifierReads sha shake P,st) := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q next ih =>
    cases q <;> simp only [simulateQ_bind,simulateQ_spec_query,Search.verifierPort,
      walletFixed,StateT.run,Search.answersAt] <;> apply ih

/-- After fixing the two public tables the two verifier calls and the extra
BBS seed read are deterministic. They see the very same wire emitted by the
wallet and make no device signing calls. -/
noncomputable def registeredAt (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (p : Profile) (pk : I.PK) (nonce wire : ByteArray) : LayoutRow base :=
  let read := encodedRegisteredReader base I (fun n : ByteArray => n) req source
  let orig := evalVerifierReads sha shake (Search.observationRead read p pk nonce wire)
  let obs := evalVerifierReads sha shake (parsedReadback base req source I v parsed p pk nonce wire)
  ⟨orig,obs,obs.map (fun o => ⟨o.binding,sha (b0Key (bbsPayload base.pedersen v o.output) bbsTag)⟩)⟩

theorem registered_fixed (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (tab : Key honest → Reply) (p : Profile) (pk : I.PK) (nonce : ByteArray)
    (wallet : OracleComp (WalletClient honest) ByteArray) (st : PassState) :
    (simulateQ (walletFixed sha shake tab) (registeredRow base I v parsed req source p pk nonce wallet)).run st =
    (fun z => (registeredAt base I v parsed req source sha shake p pk nonce z.1,z.2)) <$>
      (simulateQ (walletFixed sha shake tab) wallet).run st := by
  simp only [registeredRow,simulateQ_bind,StateT.run_bind]
  rw [← bind_pure_comp]
  apply bind_congr
  intro z
  simp only [read_fixed,pure_bind,registeredAt]
  cases hobs : evalVerifierReads sha shake (parsedReadback base req source I v parsed p pk nonce z.1) <;> rfl

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
