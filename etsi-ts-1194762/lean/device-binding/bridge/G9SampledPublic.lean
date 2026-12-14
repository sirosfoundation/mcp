-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9JointBreakOutputs
import G9SampledRegistration

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
open Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open SharedShaReplay.ShakeFork ConfiguredRawFamily
open scoped Classical
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1200000
set_option maxRecDepth 8200

namespace Sampled

variable {limbs n L : ℕ} {State : Type}
variable {k : Nat} (base : BbsEphRequest limbs n L)
variable (date : DateRangePortConfig n) (pm : PolynomialPseudonymPortConfig n k)
variable (digest : ByteArray → BindingDigest)
local notation "Output" => RegisteredWireOutput base date pm digest
local notation "O" => (fun o : Output => RegisteredWireOutput.original o)
local notation "W" => (fun o : Output => RegisteredWireOutput.width o)

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable {profile : Profile} (messageHash : ByteArray → P256Scalar)
variable {K : Type} (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
variable (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
variable (issuer : ConfiguredBbsPublicKey (base.issuerSetup bp2)) (point : issuer.point = base.issuer)
variable (nondegenerate : ∀ x : BlsG1, pairing x bp2 = 0 → x = 0)
variable {Nonce : Type}
variable (policy : RegisteredIssuerPolicy L) (encodeNonce : Nonce → ByteArray)

local notation "R" => originalScalarReads base date pm digest
local notation "V" => registeredScalarPorts base pairing bp2 O W date pm R
local notation "D" => runtimeDevicePort base O

/-- Public verifier reads, stripped of the proof-only issuer port. -/
def publicObserver (o : Output) :
    OracleComp SharedShaReplay.Client (InnerDigestNative.Observation Output limbs base.transfer.reps) := do
  let scalars ← seqFin (fun i : Fin 3 =>
    let port := V i
    let statement := port.statement o
    scalar (mixedScalarDST i, port.payload statement (port.fs.firstMsg statement (port.proof o))))
  let inner ← SharedShaReplay.sha ((D).statement o).val
  let t := (wireTail_digest_preimage ((deviceCodec base).first_decodes ((D).first o))).exists.choose
  let binding ← SharedShaReplay.sha (bindingAddress inner (BindingTail.toBytes limbs base.transfer.reps t))
  let words ← verifierWords profile limbs base.transfer.reps binding
  pure ⟨o, scalars, inner, binding, words⟩

variable (shake : ByteArray → Prefix128) (request : AnnexPresentationRequest)
    (wallet : OracleComp RawSHA Presentation)

def publicClient : OracleComp RawSHA (Result base date pm) := do
  match ← wallet with
  | none => pure none
  | some (env,input) =>
    let schema ← RawSHA.query (registeredSchemaAddress base.scope.issuerSchema)
    let envelope ← RawSHA.query (bytes env)
    let T := parseTable base schema envelope
    match readRegisteredWireOutput base date pm T request env input with
    | none => pure none
    | some o => (Option.map (fun obs => ⟨T,obs⟩)) <$> simulateQ (rawVerifier shake) (verifierClient (publicObserver (profile := profile) base date pm T pairing bp2 o))

theorem publicClient_same :
    publicClient (profile := profile) base date pm pairing bp2 shake request wallet =
    client (profile := profile) base date pm pairing bp2 keyGen key sign issuer point
      nondegenerate shake request wallet := by rfl

local notation "Answer" => MixedChallenge profile limbs base.transfer.reps base.transfer.bc
local notation "Decorated" => Output × (Fin 4 → Answer)

local notation "Siblings" => (fun i : Fin 4 => Proof (profile := profile) (deviceCodec base) V i)
abbrev Forgery (L : ℕ) := (Fin L → BLSScalar) × BlsG1 × BLSScalar
abbrev Guess (L : ℕ) := Forgery L × BLSScalar

/-- Only the public native port and the returned core pair are used. -/
def guess (r : ExtOut Decorated Siblings) : Guess L :=
  match r with
  | none => ((0,0,0),0)
  | some (o,sib) =>
    let core := runtimeBbsVerifierPort base pairing bp2 O W
    let s := core.statement o.1
    let v := s.fields.socketView (atNonce base s.nonce.val).bbsPortRequest
    let w := extractBbsCore (base.pairingData pairing bp2) v (core.proof o.1) (sib 0).1.1
    ((match w with | .sig _ m A e => (m,A,e) | _ => (0,0,0)),
      (match w with | .key e => -e | _ => 0))

local notation "C" => runtimeBbsCorePort base pairing bp2 O W keyGen key sign issuer point nondegenerate
local notation "P" => registeredPlugins base pairing bp2 O W date pm R
local notation "X" => socket (profile := profile) (deviceCodec base) V D p256_order_annihilates messageHash
  base.pedersen tomGT tomHT (fun _ => true) C P

theorem guess_same (log : List (Message L)) (r : ExtOut Decorated Siblings) :
    let a := collectCandidates (profile := profile) base date pm digest pairing bp2 messageHash
      keyGen key sign issuer point nondegenerate policy log r
    guess (profile := profile) base date pm digest pairing bp2 r = (a.forge,a.secret) := by
  rcases r with _ | ⟨o,sib⟩
  · rfl
  · let w := (X).coreRes o (sib 0)
    change ((match w with | .sig _ m A e => (m,A,e) | _ => (0,0,0)),
      (match w with | .key e => -e | _ => 0)) = _
    simp only [collectCandidates,forgeOut,keyOut]
    unfold w
    generalize (X).coreRes o (sib 0) = v
    cases v <;> rfl

end Sampled
end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
