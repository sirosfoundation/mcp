-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousFiniteReplayPlan
import DeviceBinding.AnonymousProducerPair

/-! All phases of one finite native replay schedule on the registered
byte-reader. Every row retains its own original wire and public projection.
Subsequent fork sites come only from the first row. -/
namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon Rewinding

variable {honest limbs coreCount L S T U V : Nat}
variable (base : BbsEphRequest limbs coreCount L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs coreCount L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps

structure RegisteredRow (G1 Out : Type) (L limbs reps : Nat) where
  original : Search.Observation G1 L limbs
  parsed : Option (InnerDigestNative.Observation Out limbs reps)
  forkCenter : Option Center

abbrev LayoutRow (base : BbsEphRequest limbs coreCount L) :=
  RegisteredRow BlsG1 (SelectedOutput base) L limbs base.transfer.reps

noncomputable def registeredRow (p : Profile) (pk : I.PK) (nonce : ByteArray)
    (wallet : OracleComp (WalletClient honest) ByteArray) : OracleComp (WalletClient honest) (LayoutRow base) := do
  let wire ← wallet
  let read := encodedRegisteredReader base I (fun n : ByteArray => n) req source
  let original ← simulateQ Search.verifierPort (Search.observationRead read p pk nonce wire)
  let checked ← simulateQ Search.verifierPort (parsedReadback base req source I v parsed p pk nonce wire)
  match checked with
  | none => pure ⟨original,none,none⟩
  | some obs =>
    let center ← readCenter obs.binding (bbsPayload base.pedersen v obs.output)
    pure ⟨original,some obs,some center⟩

def rowCenter (r : LayoutRow base × WalletLog honest) : Option Center := do
  let _ ← r.1.original.accepted
  r.1.forkCenter

def passCount (p : Profile) (limbs S T U V : Nat) :=
  1 + (S + limbs*T + (match p with | .sharedBit => 1 | .separatePA => 129)*U + V)

/-- The only inputs to selecting a later job are the original public
projection and its two finite hash outputs. -/
noncomputable def registeredRows (p : Profile) (pk : I.PK) (nonce : ByteArray)
    (wallet : OracleComp (WalletClient honest) ByteArray) (S T U V : Nat) (words : Fin S → Prefix128)
    (initial : LocalShakeCache) :=
  let P := registeredRow base I v parsed req source p pk nonce wallet
  let pick := selectOriginal (limbs := limbs) (rowCenter base (honest := honest)) p S T U V
  allPasses base.transfer.reps P (fun i rows => phase words (pick i rows))
    (passCount p limbs S T U V) 0 [] fixedTape.empty initial

theorem registeredRows_eagerFamily {W : Type} [Finite W] (H : W → ByteArray → BindingDigest)
    (keys : Fin honest → EnrollmentSecret) (p : Profile) (pk : I.PK) (nonce : ByteArray)
    (wallet : OracleComp (WalletClient honest) ByteArray) (S T U V : Nat) (words : Fin S → Prefix128)
    (initial : LocalShakeCache) (logs : W → Logs honest) :
    let P := registeredRow base I v parsed req source p pk nonce wallet
    let pick := selectOriginal (limbs := limbs) (rowCenter base (honest := honest)) p S T U V
    ∃ (signedAddrs : List (Key honest)) (shakeAddrs : Cache honest → List ByteArray), ∀ w,
      (do let s ← Signing.Table.prefill (draw keys) signedAddrs (fun _ => none)
          let t ← Signing.Table.prefill (fun _ => $ᵗ Prefix128) (shakeAddrs s) initial
          let family ← fixedTape.eagerTable (fun q =>
            let j := phase words q
            signedPass ((H w) ∘ j.fixed (H w) base.transfer.reps) (fun k => (s k).getD none)
              (simulateQ (nativeAt (fun k => (t k).getD 0)) (j.wallet P)))
          pure (evalCollect family pick (passCount p limbs S T U V) 0 [])) =ᵈ
      ((fun z => z.1.1.1) <$> fixedRun (H w) keys (compiled
        (registeredRows base I v parsed req source p pk nonce wallet S T U V words initial)
        (fun _ => none)) (logs w)) := by
  intro P pick
  exact allPasses_eagerFamily H keys base.transfer.reps P (fun _ => phase words) (fun _ => pick)
    (passCount p limbs S T U V) logs initial

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
