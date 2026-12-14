-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9PhysicalReadback

/-! # Exact acceptance of the scored physical wire program

A regression for both directions, including rejected parses and absent
outputs. The score is exactly the original four-entry acceptance predicate
on the envelope and presentation actually returned by the raw prover.
-/

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire
open Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay

set_option exponentiation.threshold 1024
set_option maxHeartbeats 700000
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

local notation "Obs(" H ")" => InnerDigestNative.Observation (Wire(H)) limbs base.transfer.reps
local notation "V(" H ")" => verifier base date pm pairing bp2 keyGen key sign issuer point nondegenerate H
local notation "Tail(" H ")" => tail base date pm pairing bp2 keyGen key sign issuer point nondegenerate H
local notation "Fixed(" T "," H ")" => fixedObservation (profile := profile) base.pedersen (V(T)) H shake (Tail(T))
local notation "Scored" => Result base date pm
local notation "Reply" => Nat ⊕ DeviceAnswer profile limbs base.transfer.reps base.transfer.bc

variable (request : AnnexPresentationRequest)
variable (P : OracleComp RawSHA Presentation)
local notation "Reader(" H ")" => readRegisteredWireOutput base date pm H request
local notation "ClientRun" => client (profile := profile) base date pm pairing bp2 keyGen key sign
  issuer point nondegenerate shake request P

local notation "Score" => score (profile := profile) base date pm pairing bp2 fits
local notation "View(" H "," env ")" => parseAt base H env
variable (ik : K) (nonce : Nonce)

private theorem full_to_parse (H : PublicSHA) (env : Octets) (input : ByteArray)
    (r : Wire(H)) (read : Reader(H) env input = some r) :
    ∃ (o : Wire(View(H,env))) (he : o.output.envelope = env),
      Reader(View(H,env)) env input = some o ∧ reindex base date pm H env o he = r := by
  obtain ⟨hr, he, hi⟩ := readRegisteredWireOutput_inputs base date pm H read
  have schema : NamesSchema r.request base.scope.issuerSchema (View(H,env)) := by
    have name := r.schema
    unfold NamesSchema schemaReplyBytes at name ⊢
    simpa only [parse_schema] using name
  have eq : readOriginalScalarPlugins date pm (View(H,env)) r.output =
      readOriginalScalarPlugins date pm H r.output := by
    unfold readOriginalScalarPlugins
    simp only [he, parse_envelope]
  let o : Wire(View(H,env)) :=
    ⟨r.request, r.oneCredential, r.threePlugins, schema, r.registration, r.pluginBinding, r.output,
      r.canonicalEnvelope, r.scalarResult, eq.trans r.scalarRead⟩
  refine ⟨o, he, ?_, rfl⟩
  have initial : readRegisteredWireOutput base date pm (View(H,env)) r.request
      r.output.envelope r.output.presentation = some o := o.read
  rw [hi, he, hr] at initial
  exact initial

/-- Two-way agreement keeps the verifier acceptance event intact, on every
individual public table, including an adaptive or aborting prover. -/
theorem client_accepts_iff
    (matched : (key ik).publicKey.point = base.issuer)
    (sampled : request.nonce = encodeNonce nonce) (H : PublicSHA) :
    Score (run ClientRun H) = true ↔
      ∃ (env : Octets) (input : ByteArray) (r : Wire(H)),
        run P H = some (env, input) ∧ Reader(H) env input = some r ∧
        Good(H) ik nonce Decorate(H,shake,r) := by
  rw [client_exact]
  constructor
  · cases emitted : run P H with
    | none => exact fun bad => by cases bad
    | some pair =>
      obtain ⟨env,input⟩ := pair
      simp only [Option.bind]
      cases parsed : Reader(View(H,env)) env input with
      | none => exact fun bad => by cases bad
      | some o =>
        intro accepted
        obtain ⟨hr, he, hi⟩ := readRegisteredWireOutput_inputs base date pm (View(H,env)) parsed
        have checks := (score_iff (profile := profile) base date pm pairing bp2 keyGen key sign issuer
          point nondegenerate shake fits H env o he).mp accepted
        let r := reindex base date pm H env o he
        refine ⟨env, input, r, rfl, ?_, ?_⟩
        · have original : readRegisteredWireOutput base date pm H o.request
              o.output.envelope o.output.presentation = some r := r.read
          rw [hi, he, hr] at original
          exact original
        · exact accepted_of_checks base date pm pairing bp2 keyGen key sign issuer point nondegenerate
            encodeNonce shake fits request ik nonce matched sampled H r hr checks
  · rintro ⟨env, input, r, emitted, read, good⟩
    obtain ⟨o, he, parsed, same⟩ := full_to_parse base date pm request H env input r read
    simp only [emitted, Option.bind, parsed, Option.map_some]
    apply (score_iff (profile := profile) base date pm pairing bp2 keyGen key sign issuer point
      nondegenerate shake fits H env o he).mpr
    rw [same]
    intro i
    have all := (Bool.and_eq_true_iff.mp good.1).2
    have check := List.all_eq_true.mp all i (List.mem_finRange i)
    dsimp only [publicWords] at check
    rw [mixedReply_publicWord] at check
    exact check

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire
