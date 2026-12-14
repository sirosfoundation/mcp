-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9PhysicalRecovery
import DeviceBinding.RegisteredVerifierReadsCost
import DeviceBinding.AcceptedDigestTail
import DeviceBinding.SelectedOriginalAuthentication

/-! # Scored four-entry wire verification over the physical SHA interface

For a fixed registration and request, first obtain the two digest cells
used by the schema and envelope readers. Then invoke the registered verifier
observer, with XMD lowered to SHA and SHAKE supplied separately. The issuer
and scope setup are fixed before this program. The proof does not authorize
a change of setup between replays.
-/

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire
open Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {limbs coreCount L k : Nat} (base : BbsEphRequest limbs coreCount L)
variable (date : DateRangePortConfig coreCount) (pm : PolynomialPseudonymPortConfig coreCount k)

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable {profile : Profile}
local notation "MsgHash(" H ")" => (InnerDigestSigning.p256Representative ∘ H)
variable {K : Type} (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
variable (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
variable (issuer : ConfiguredBbsPublicKey (base.issuerSetup bp2)) (point : issuer.point = base.issuer)
variable (nondegenerate : ∀ x : BlsG1, pairing x bp2 = 0 → x = 0)
variable {Nonce : Type}
variable (policy : RegisteredIssuerPolicy L) (encodeNonce : Nonce → ByteArray)

local notation "Wire(" H ")" => RegisteredWireOutput base date pm H
local notation "Orig(" H ")" => (fun o : Wire(H) => RegisteredWireOutput.original o)
local notation "Wide(" H ")" => (fun o : Wire(H) => RegisteredWireOutput.width o)
local notation "Ports(" H ")" => registeredScalarPorts base pairing bp2 (Orig(H)) (Wide(H)) date pm
  (originalScalarReads base date pm H)
local notation "Dev(" H ")" => runtimeDevicePort base (Orig(H))
local notation "Address(" H ")" => keys (deviceCodec base) (Ports(H)) (Dev(H))

variable (shake : ByteArray → Prefix128) (fits : base.transfer.bc ≤ 384)

open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open scoped Classical
noncomputable section
local notation "Words(" H "," G ")" => publicWords (profile := profile) base date pm H pairing bp2 G fits
local notation "Decorate(" H "," G "," o ")" => (o, Words(H,G) o)
local notation "Pass(" H "," G ")" => publicCheckAt (profile := profile) base date pm H pairing bp2 G fits
local notation "Good(" H ")" => realLayoutOriginalAccepted (profile := profile) base date pm H pairing bp2
  MsgHash(H) keyGen key sign issuer point nondegenerate encodeNonce

local notation "I" => BbsIssuerSetup.issuerModel (base.issuerSetup bp2) keyGen key sign
local notation "Obs(" H ")" => InnerDigestNative.Observation (Wire(H)) limbs base.transfer.reps

/-- All four ports are the registered G9 ports. -/
def verifier (H : PublicSHA) :
    PreNonceVerifier BlsG1 TomPoint (Wire(H)) limbs coreCount L base.transfer I base.pedersen :=
  ⟨deviceCodec base, Dev(H), Ports(H),
    runtimeBbsCorePort base pairing bp2 (Orig(H)) (Wide(H)) keyGen key sign issuer point nondegenerate,
    registeredPlugins base pairing bp2 (Orig(H)) (Wide(H)) date pm (originalScalarReads base date pm H),
    fun _ => true⟩

local notation "V(" H ")" => verifier base date pm pairing bp2 keyGen key sign issuer point nondegenerate H

/-- Read the five original fields in exactly the widths of the public binding callback. -/
def tail (H : PublicSHA) : ParsedBindingTail base.pedersen (V(H)) where
  tail o := (wireTail_digest_preimage ((deviceCodec base).first_decodes ((Dev(H)).first o))).exists.choose
  sameBytes o := (wireTail_digest_preimage ((deviceCodec base).first_decodes ((Dev(H)).first o))).exists.choose_spec

local notation "Tail(" H ")" => tail base date pm pairing bp2 keyGen key sign issuer point nondegenerate H
local notation "Reads(" H ")" => registeredVerifierReads (profile := profile) base.pedersen (V(H)) (Tail(H))
local notation "Fixed(" T "," H ")" => fixedObservation (profile := profile) base.pedersen (V(T)) H shake (Tail(T))

/-- The two-cell view is only used to type the parsed output. All later
verifier queries go through the public oracle, even on repeated inputs. -/
def parseTable (schema env : BindingDigest) : PublicSHA :=
  fun addr => if addr = registeredSchemaAddress base.scope.issuerSchema then schema else env

def parseAt (H : PublicSHA) (env : Octets) :=
  parseTable base (H (registeredSchemaAddress base.scope.issuerSchema)) (H (bytes env))

@[simp] theorem parse_schema (H : PublicSHA) (env : Octets) :
    parseAt base H env (registeredSchemaAddress base.scope.issuerSchema) =
      H (registeredSchemaAddress base.scope.issuerSchema) := by
  simp [parseAt,parseTable]

@[simp] theorem parse_envelope (H : PublicSHA) (env : Octets) :
    parseAt base H env (bytes env) = H (bytes env) := by
  unfold parseAt parseTable
  split
  · next eq => rw [eq]
  · rfl

/-- SHAKE is fixed throughout a SHA replay. -/
def rawVerifier : QueryImpl VerifierReads (OracleComp RawSHA)
  | .inl msg => RawSHA.query msg
  | .inr msg => pure (shake msg)

theorem rawVerifier_exact {A : Type} (H : PublicSHA) (P : OracleComp VerifierReads A) :
    run (simulateQ (rawVerifier shake) P) H = evalVerifierReads H shake P := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q cont ih =>
    cases q with
    | inl k => simpa [run,rawVerifier,evalVerifierReads] using ih (H k)
    | inr k => simpa [run,rawVerifier,evalVerifierReads] using ih (shake k)

theorem rawVerifier_cost {A : Type} (P : OracleComp VerifierReads A) (q : Nat)
    (budget : IsQueryBoundP P (verifierCost true false) q) :
    IsQueryBoundP (simulateQ (rawVerifier shake) P) (fun _ => True) q := by
  apply budget.simulateQ_of_step
  · rintro (k | k) h
    · exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
    · cases h
  · rintro (k | k) h
    · exact (h rfl).elim
    · exact isQueryBoundP_pure _ _ _

/-- Keep the parsed record and the actual public observation. A missing
presentation or rejected parse yields no observation. -/
abbrev Result := Option ((T : PublicSHA) × Obs(T))

variable (request : AnnexPresentationRequest)
local notation "Reader(" H ")" => readRegisteredWireOutput base date pm H request

def onWire (env : Octets) (input : ByteArray) : OracleComp RawSHA (Result base date pm) := do
  let schema ← RawSHA.query (registeredSchemaAddress base.scope.issuerSchema)
  let envelope ← RawSHA.query (bytes env)
  let T := parseTable base schema envelope
  match Reader(T) env input with
  | none => pure none
  | some o => (Option.map (fun obs => ⟨T, obs⟩)) <$> simulateQ (rawVerifier shake) (Reads(T) o)

local notation "OnWire" => onWire (profile := profile) base date pm pairing bp2 keyGen key sign
  issuer point nondegenerate shake request

theorem onWire_exact (H : PublicSHA) (env : Octets) (input : ByteArray) :
    run (OnWire env input) H =
      let T := parseAt base H env
      (Reader(T) env input).map (fun o => ⟨T, Fixed(T,H) o⟩) := by
  let T := parseAt base H env
  simp only [onWire,run,simulateQ_bind,simulateQ_spec_query,pure_bind]
  change run (A := Result base date pm) (match Reader(T) env input with
    | none => pure none
    | some o => Option.map (fun obs => ⟨T, obs⟩) <$> simulateQ (rawVerifier shake) (Reads(T) o)) H = _
  cases h : Reader(T) env input with
  | none => rfl
  | some o =>
    have eq := (rawVerifier_exact shake H (Reads(T) o)).trans
      (registeredVerifierReads_eval base.pedersen (V(T)) (Tail(T)) o H shake)
    unfold run at eq ⊢
    rw [simulateQ_map,eq]
    rfl

abbrev Presentation := Option (Octets × ByteArray)
variable (P : OracleComp RawSHA Presentation)

/-- Feed the actual emitted envelope and presentation to the verifier, on
the same physical SHA table that supplied the prover. -/
def client : OracleComp RawSHA (Result base date pm) := do
  match ← P with
  | none => pure none
  | some (env, input) => OnWire env input

local notation "ClientRun" => client (profile := profile) base date pm pairing bp2 keyGen key sign
  issuer point nondegenerate shake request P

theorem client_exact (H : PublicSHA) :
    run ClientRun H =
      (run P H).bind fun pair =>
        let T := parseAt base H pair.1
        (Reader(T) pair.1 pair.2).map (fun o => ⟨T, Fixed(T,H) o⟩) := by
  unfold client run
  rw [simulateQ_bind]
  change run (match run P H with
    | none => pure none
    | some (env, input) => OnWire env input) H = (run P H).bind _
  cases run P H with
  | none => rfl
  | some pair =>
    exact onWire_exact (profile := profile) base date pm pairing bp2 keyGen key sign issuer point
      nondegenerate shake request H pair.1 pair.2

/-- The two parse reads and the exact SHA budget of the existing registered
observer. SHAKE is fixed, so its one read does not consume a SHA query. -/
theorem client_cost (q : Nat) (budget : IsQueryBoundP P (fun _ => True) q) :
    IsQueryBoundP ClientRun (fun _ => True)
      (q + (limbs * base.transfer.reps + 19 + nativePaQueries profile)) := by
  unfold client
  apply isQueryBoundP_bind budget
  rintro (_ | ⟨env,input⟩) _
  · exact isQueryBoundP_pure _ _ _
  · unfold onWire
    have once (k : ByteArray) : IsQueryBoundP (RawSHA.query k : OracleComp RawSHA BindingDigest) (fun _ => True) 1 :=
      (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
    rw [show limbs * base.transfer.reps + 19 + nativePaQueries profile =
      1 + (1 + (limbs * base.transfer.reps + 17 + nativePaQueries profile)) by omega]
    apply isQueryBoundP_bind (once _)
    intro schema _
    apply isQueryBoundP_bind (once _)
    intro envelope _
    dsimp only
    split
    · exact isQueryBoundP_pure _ _ _
    next o _ =>
      rw [isQueryBoundP_map_iff]
      apply rawVerifier_cost
      simpa only [Bool.toNat_true, Bool.toNat_false, Nat.mul_one, Nat.add_zero] using
        registeredVerifierReads_cost true false base.pedersen (V(parseTable base schema envelope))
          (profile := profile) (Tail(parseTable base schema envelope)) o

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire
