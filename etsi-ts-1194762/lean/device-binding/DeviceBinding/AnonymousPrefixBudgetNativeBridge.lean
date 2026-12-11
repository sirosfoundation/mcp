-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPrefixBudgetAllPins
import DeviceBinding.AnonymousPrefixBudgetSeedRoutes
import DeviceBinding.AnonymousRegisteredReplayRows
import DeviceBinding.AnonymousProducerReadback
import DeviceBinding.AnonymousProducerOriginal
import DeviceBinding.G9BbsPort

/-! # The registered row's physical center equals the audited byte addresses -/

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {honest limbs N L : Nat}
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (request : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (full : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))

/-- The selected original's native row center, evaluated at the physical
public SHA table and the SHAKE table of the same original. -/
noncomputable def nativeCenterAt (p : Profile) (pk : I.PK) (nonce wire : ByteArray)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) : Option (BindingDigest × BindingDigest) :=
  (evalVerifierReads sha shake (parsedReadback base request full I v parsed p pk nonce wire)).map
    (fun obs => (obs.binding, sha (b0Key (bbsPayload base.pedersen v obs.output) bbsTag)))

private theorem fixedPublic_map {A B : Type} (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp MixedPublicReads A) (f : A → B) :
    fixedPublic sha shake (f <$> P) = f <$> fixedPublic sha shake P := by
  simp only [fixedPublic, fixedMixedShake, simulateQ_map]

/-- The actual first row's center comes from the same verifier input and
native BBS payload computed by `parsedReadback`. Other verifier reads are
resolved on the same tables and leave the signing history alone. -/
theorem registeredRow_center_fixed (p : Profile) (pk : I.PK) (nonce : ByteArray)
    (wallet : OracleComp (WalletClient honest) ByteArray) (keys : Fin honest → EnrollmentSecret)
    (logs : Logs honest) (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    fixedPublic sha shake ((fun z => z.1.forkCenter.map (fun c => (c.binding,c.bbsSeed))) <$>
      runWallet keys (registeredRow base I v parsed request full p pk nonce wallet) logs) =
    (fun z => nativeCenterAt base I v parsed request full p pk nonce z.1 sha shake) <$>
      fixedPublic sha shake (runWallet keys wallet logs) := by
  simp only [map_eq_bind_pure_comp, registeredRow, walletBind, fixedPublic_bind, bind_assoc, Function.comp_apply]
  apply bind_congr
  rintro ⟨wire, logs⟩
  simp only [verifiedMixed, fixedPublic_map, fixedPublic_runReader, map_pure, pure_bind]
  simp only [Function.comp_apply, nativeCenterAt]
  cases h : evalVerifierReads sha shake (parsedReadback base request full I v parsed p pk nonce wire) with
  | none => rfl
  | some obs =>
    simp only [walletBind, readCenter_seed, bind_map_left, fixedPublic_bind]
    rfl

/-- Structural conditions on the exact native port and retained tail of a
successfully dispatched original, all at the byte addresses used by forks. -/
def NativeCenterAddresses (tail : ByteArray → Option DeviceBindingTailBytes) : Prop :=
  ∀ p pk nonce wire env (reg : AnnexRequestRegistration base (request p pk nonce)) (out : BbsEphOutput reg.native),
    readRegisteredBbsEphOutput base (request p pk nonce) env wire = some ⟨reg,out⟩ →
    let selected : SelectedOutput base := ⟨(request p pk nonce).nonce,out⟩
    innerMessage base.pedersen v selected = (signingTarget (bbsEphDevicePort reg.native) out).message ∧
    bbsPayload base.pedersen v selected = bytes out.bbs.challengePayload ∧
    tail wire = some (BindingTail.toBytes limbs base.transfer.reps (parsed.tail selected))

/-- Match the two coordinates on a supported registered parser output,
using only concrete equality of the native message, BBS payload and tail. -/
theorem nativeCenterAt_eq_registeredCenterAt (tail : ByteArray → Option DeviceBindingTailBytes)
    (addresses : NativeCenterAddresses base I v parsed request tail)
    (p : Profile) (pk : I.PK) (nonce wire : ByteArray)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (env : Octets) (reg : AnnexRequestRegistration base (request p pk nonce)) (out : BbsEphOutput reg.native)
    (answered : evalVerifierReads sha shake (full p pk nonce wire) = some env)
    (selected : readRegisteredBbsEphOutput base (request p pk nonce) env wire = some ⟨reg,out⟩) :
    nativeCenterAt base I v parsed request full p pk nonce wire sha shake =
      registeredCenterAt base (request p pk nonce) (some env) tail wire sha := by
  obtain ⟨message, payload, parsedTail⟩ := addresses p pk nonce wire env reg out selected
  rw [nativeCenterAt, parsedReadback_exact base request full I v parsed p pk nonce wire sha shake env reg out answered selected]
  simp only [registeredCenterAt, Option.bind_some, selected, parsedTail, Option.map_some, fixedObservation]
  rw [message, payload]

private theorem evalVerifierReads_bind {A B : Type} (P : OracleComp VerifierReads A)
    (next : A → OracleComp VerifierReads B) (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    evalVerifierReads sha shake (P >>= next) = evalVerifierReads sha shake (next (evalVerifierReads sha shake P)) := by
  simp only [evalVerifierReads, simulateQ_bind]
  rfl

theorem nativeCenterAt_eq_byteCenter (tail : ByteArray → Option DeviceBindingTailBytes)
    (addresses : NativeCenterAddresses base I v parsed request tail)
    (p : Profile) (pk : I.PK) (nonce wire : ByteArray)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    nativeCenterAt base I v parsed request full p pk nonce wire sha shake =
      registeredCenterAt base (request p pk nonce) (evalVerifierReads sha shake (full p pk nonce wire)) tail wire sha := by
  cases h : evalVerifierReads sha shake (full p pk nonce wire) with
  | none =>
    rw [nativeCenterAt, parsedReadback, evalVerifierReads_bind, h]
    rfl
  | some env =>
    cases selected : readRegisteredBbsEphOutput base (request p pk nonce) env wire with
    | none =>
      rw [nativeCenterAt, parsedReadback, evalVerifierReads_bind, h]
      simp [selected, registeredCenterAt, evalVerifierReads]
      rfl
    | some result =>
      obtain ⟨reg,out⟩ := result
      exact nativeCenterAt_eq_registeredCenterAt base I v parsed request full tail addresses
        p pk nonce wire sha shake env reg out h selected

/-- Every fixed SHA/SHAKE world gives the same center whether the bounded
audit reads the raw selected addresses or the physical producer keeps its
registered observation. This includes complete rejection of either reader. -/
theorem registeredRow_center_eq_pinPass {Nonce : Type} (encode : Nonce → AnnexVerifierNonce)
    (tail : ByteArray → Option DeviceBindingTailBytes) (addresses : NativeCenterAddresses base I v parsed request tail)
    (p : Profile) (pk : I.PK) (n : Nonce) (roles : List (Option SMRound))
    (wallet : OracleComp (WalletClient honest) ByteArray) (keys : Fin honest → EnrollmentSecret)
    (logs : Logs honest) (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    fixedPublic sha shake ((fun z => z.1.forkCenter.map (fun c => (c.binding,c.bbsSeed))) <$>
      runWallet keys (registeredRow base I v parsed request full p pk (encode n).val wallet) logs) =
    fixedPublic sha shake (registeredAllPinPass base encode (fun (_ : Unit) _ => Prod.fst <$> runWallet keys wallet logs)
      p (fun _ => pk) request full tail roles () n) := by
  rw [registeredRow_center_fixed, registeredAllPinPass_fixedCenter, fixedPublic_map, Functor.map_map]
  congr 1
  funext z
  exact nativeCenterAt_eq_byteCenter base I v parsed request full tail addresses p pk (encode n).val z.1 sha shake

/-- At the actual dispatch, registration gives the G9 nonce-width premise.
The two original byte addresses and the retained EPH tail are exactly those
of its native G9 device and BBS ports. -/
theorem selectedRegisteredG9Cells {req : AnnexPresentationRequest}
    (reg : AnnexRequestRegistration base req) (out : BbsEphOutput reg.native)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2) :
    let original : Unit → Σ nonce : ByteArray, BbsEphOutput (G9.atNonce base nonce) := fun _ => ⟨req.nonce,out⟩
    let width : ∀ o, (original o).1.size ≤ 64 := fun _ => reg.native_bounds.2.2.2.1
    let device := G9.runtimeDevicePort base original
    let bbs := G9.runtimeBbsVerifierPort base pairing bp2 original width
    (device.statement ()).val = (signingTarget (bbsEphDevicePort reg.native) out).message ∧
    bbs.payload (bbs.statement ()) (bbs.fs.firstMsg (bbs.statement ()) (bbs.proof ())) = bytes out.bbs.challengePayload ∧
    (device.first ()).val = (bbsEphDevicePort reg.native |>.first out).val := by
  intro original width device bbs
  exact ⟨rfl, G9.runtimeBbsPayload_original base pairing bp2 original width (), rfl⟩

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
