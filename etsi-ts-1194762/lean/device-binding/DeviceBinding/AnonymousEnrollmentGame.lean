-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousEnrollmentRegistry
import DeviceBinding.MixedPublicShakeExecution

/-! # The original run of anonymous multi-enrollment authentication

The challenger fixes one issuer and schema, then registers keys and issues
credentials before sampling the request nonce. A single presentation goes to
the mode-1 verifier. Its inputs are the issuer public key, the request nonce,
and the actual presentation bytes. The verifier has the fixed deployment and
the two public hash ports. Ownership and the signer logs stay game state.
-/

namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec Socket SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon
open Signing.ReplayAuxiliary (embed)

private local instance : Module P256Scalar P256Point :=
  p256ScalarModule p256_order_annihilates

variable {honest controlled L width limbs : Nat} {G1 : Type}

abbrev IssueSpec (honest controlled L : Nat) (G1 : Type) :=
  (Owner honest controlled × (Fin L → BLSScalar)) →ₒ Option (G1 × BLSScalar)

abbrev IssueClient (honest controlled L : Nat) (G1 : Type) :=
  MixedPublicReads + IssueSpec honest controlled L G1

variable [AddCommGroup G1] [Module BLSScalar G1]

/-- Every successful credential enters the same issuer log, with the exact
signed vector and its canonical enrolled point. Refusals leave it alone. -/
def issueStep (I : Issuer BLSScalar G1 L) (key : I.K)
    (registry : Registry honest controlled) (schema : Schema L width limbs) :
    QueryImpl (IssueClient honest controlled L G1)
      (StateT (List (Issuance registry schema)) (OracleComp MixedPublicReads))
  | .inl query => StateT.lift (MixedPublicReads.query query)
  | .inr (owner, messages) =>
    match admit registry schema (I.dom (I.pk key)) owner messages with
    | none => pure none
    | some entry =>
      match I.sign key entry.record.messages with
      | none => pure none
      | some signature => do
        modify (entry :: ·)
        pure (some signature)

/-- One private, chronological signing history per honest point. Controlled
keys have no oracle handle. The wallet can sign locally under keys it holds. -/
abbrev Logs (honest : Nat) := Fin honest → SigningLog

namespace Logs

def record (logs : Logs honest) (who : Fin honest) (message : ByteArray)
    (reply : Option (Signing.Signature P256Scalar)) : Logs honest :=
  Function.update logs who (Signing.advanceLog (0, logs who) message reply).2

theorem record_other (logs : Logs honest) {who other : Fin honest} (different : other ≠ who)
    (message : ByteArray) (reply : Option (Signing.Signature P256Scalar)) :
    record logs who message reply other = logs other :=
  Function.update_of_ne different _ _

end Logs

/-- All signing calls share the original one-key signer’s physical
randomized ECDSA implementation, indexed by which honest key to use. -/
abbrev WalletClient (honest : Nat) :=
  (unifSpec + ((Fin honest × ByteArray) →ₒ Option (Signing.Signature P256Scalar))) + ReplayAux

noncomputable def walletStep (secrets : Fin honest → EnrollmentSecret) :
    QueryImpl (WalletClient honest) (StateT (Logs honest) (OracleComp MixedPublicReads))
  | .inl (.inl n) => StateT.lift (MixedPublicReads.query (.inl (.inl n)))
  | .inl (.inr (who, message)) => fun logs => do
    let (reply, history) ← embed
      ((Signing.DigestReplay.impl p256XModOrder p256Generator InnerDigestSigning.p256Representative
        (secrets who).val (.inr message)).run (logs who))
    pure (reply, Function.update logs who history)
  | .inr (.inl (.inl bytes)) => StateT.lift (MixedPublicReads.query (.inl (.inr bytes)))
  | .inr (.inl (.inr (dst, bytes))) => StateT.lift (embed (bbsScalarView <$> nativeExpand bytes dst))
  | .inr (.inr bytes) => StateT.lift (MixedPublicReads.query (.inr bytes))

/-- The signer histories count physical calls, with fresh signing randomness
on each request and the same ideal SHA-256 replies as direct hashes and XMD. -/
noncomputable def runWallet {A : Type} (secrets : Fin honest → EnrollmentSecret)
    (wallet : OracleComp (WalletClient honest) A) (initial : Logs honest) :
    OracleComp MixedPublicReads (A × Logs honest) :=
  (simulateQ (walletStep secrets) wallet).run initial

variable {PK Nonce State : Type}

/-- From one accepting verifier call, retain the exact signing bytes and
announced P-256 point K and the EV-3 commitments in schema order. The latter
are the original BBS commitments at the designated device positions. -/
structure AcceptedView (G1 : Type) (L limbs : Nat) where
  target : Signing.LateTarget P256Point ByteArray
  domain : BLSScalar
  signedIndex : Fin limbs → Fin L
  commitments : Fin limbs → G1

/-- A fixed deployment instantiates one reader at either challenge profile.
The reader checks one credential in the submitted presentation bytes
and returns its public projection on acceptance. It uses no wallet or signing inputs. -/
abbrev Mode1Reader (PK Nonce G1 : Type) (L limbs : Nat) :=
  Profile → PK → Nonce → ByteArray → OracleComp VerifierReads (Option (AcceptedView G1 L limbs))

def runReader {A : Type} (read : OracleComp VerifierReads A) : OracleComp MixedPublicReads A :=
  simulateQ (fun
    | .inl bytes => MixedPublicReads.query (.inl (.inr bytes))
    | .inr bytes => MixedPublicReads.query (.inr bytes)) read

/-- Canonical projection to use after the mode-1 acceptance check. The
commitments are obtained from the decoded original device statement at the
fixed EV-3 positions. Message bytes and point K come from the existing
canonical signing target. The reader also checks the fixed issuer and domain
and the actual BBS signed indexes before returning this view. -/
noncomputable def canonicalAcceptedView {Tom Out : Type} {coreCount : Nat} {cfg : TransferConfig}
    {codec : DeviceCanonicalCodecs G1 Tom limbs cfg.reps coreCount}
    (device : CanonicalDevicePort codec Out) (out : Out)
    (domain : BLSScalar) (signedIndex : Fin limbs → Fin L) : AcceptedView G1 L limbs :=
  ⟨CanonicalFourSlot.signingTarget device out, domain, signedIndex,
    fun j => (DeviceCanonicalCodecs.Stmt.decoded codec (device.statement out)).coreCommitments
      (codec.request.corePosition j)⟩

/-- The digest is read at the accepted signing message on the same public
SHA-256 port that supplied all signing and verifier replies. -/
structure RetainedAcceptance (G1 : Type) (L limbs : Nat) where
  view : AcceptedView G1 L limbs
  digest : BindingDigest

/-- The retained original includes no response from replay. The full log for
a reduction is derived separately by appending replay-only entries per key. -/
structure Original (schema : Schema L width limbs) (PK Nonce G1 : Type) (honest controlled : Nat) where
  registry : Registry honest controlled
  issued : List (Issuance registry schema)
  issuerKey : PK
  issuerDomain : BLSScalar
  profile : Profile
  nonce : Nonce
  presentation : ByteArray
  accepted : Option (RetainedAcceptance G1 L limbs)
  originalLogs : Logs honest

structure LogViews (honest : Nat) where
  original : Logs honest
  replayOnly : Logs honest

def LogViews.full (logs : LogViews honest) : Logs honest :=
  fun who => logs.original who ++ logs.replayOnly who

/-- Independently of recovery, this is the original verifier's acceptance
event. It reports no hidden credential identity. -/
def Original.Accepts {schema : Schema L width limbs}
    (original : Original schema PK Nonce G1 honest controlled) : Prop :=
  original.accepted.isSome = true

variable [SampleableType Nonce]

/-- Duplicate registration aborts the original experiment. There are no
registration, corruption, or credential issuance calls after the nonce.
The wallet receives the phase state and nonce. The verifier sees only its
public inputs and shares both public tables with the other phases. -/
noncomputable def originalRun (I : Issuer BLSScalar G1 L) (schema : Schema L width limbs)
    (profile : Profile) (read : Mode1Reader I.PK Nonce G1 L limbs)
    (chooseControlled : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
    (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)
    (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray) :
    OracleComp MixedPublicReads (Option (Original schema I.PK Nonce G1 honest controlled)) := do
  let secrets ← liftComp (sampleHonestKeys honest) MixedPublicReads
  let honestKeys := honestPublicKey ∘ secrets
  let controlledKeys ← chooseControlled honestKeys
  match register honestKeys controlledKeys with
  | none => pure none
  | some registry =>
    let key ← liftComp I.keyGen MixedPublicReads
    let (state, issued) ← (simulateQ (issueStep I key registry schema) (pre (I.pk key) registry.publicKey)).run []
    let nonce ← liftComp ($ᵗ Nonce) MixedPublicReads
    let (presentation, originalLogs) ← runWallet secrets (wallet state nonce) (fun _ => [])
    let view ← runReader (read profile (I.pk key) nonce presentation)
    let accepted ← match view with
      | none => pure none
      | some observed => do
        let digest ← MixedPublicReads.query (.inl (.inr observed.target.message))
        pure (some ⟨observed, digest⟩)
    pure (some ⟨registry, issued, I.pk key, I.dom (I.pk key), profile, nonce, presentation, accepted, originalLogs⟩)

/-- The same lazy ideal tables back the full original experiment, starting
with an empty SHA-256 table and a separate empty SHAKE table. -/
noncomputable def runOriginal (I : Issuer BLSScalar G1 L) (schema : Schema L width limbs)
    (profile : Profile) (read : Mode1Reader I.PK Nonce G1 L limbs)
    (chooseControlled : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
    (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)
    (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray) :
    ProbComp (Option (Original schema I.PK Nonce G1 honest controlled)) :=
  runMixedPublic (originalRun I schema profile read chooseControlled pre wallet) (fun _ => none)

end DeviceBinding.AnonymousEnrollment
