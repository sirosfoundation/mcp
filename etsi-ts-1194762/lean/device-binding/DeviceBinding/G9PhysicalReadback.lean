-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9PhysicalVerifier

/-! # Readback for a scored physical program

The score is the existing native verifier on its observed public answers.
Parsing and scoring see only physical oracle replies. The recovery reader
later replays the original request and bytes against the complete table.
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

/-- Reread the exact original bytes, discarding the parse-time table view. -/
def decode (H : PublicSHA) : Scored → Option (Wire(H))
  | none => none
  | some ⟨_, obs⟩ => Reader(H) obs.output.output.envelope obs.output.output.presentation

/-- The selected scalar address is the actual payload the observer used. -/
def scalarMessage : Scored → Fin 3 → ByteArray
  | none => fun _ => ByteArray.empty
  | some ⟨T, obs⟩ => fun i => rolePayload (Ports(T)) i.castSucc obs.output

private theorem signingFrame {T : PublicSHA} (o : Wire(T)) (len : o.request.nonce.size = 32) :
    ∃ frame : DeviceFrame, (deviceCodec base).hashIn ((Dev(T)).statement o) ((Dev(T)).first o) = frame.key := by
  obtain ⟨_, _, statement, hn, msg, _, _⟩ := registeredBbsEph_signingFrame o.originalRead rfl
  exact ⟨⟨statement, o.request.nonce, hn, len, ((Dev(T)).first o).val⟩, Prod.ext msg rfl⟩

private def fallback (width : request.nonce.size = 32) : DeviceFrame :=
  ⟨ByteArray.empty, request.nonce, ByteArray.empty, width,
    ⟨ByteArray.empty, ByteArray.empty, ByteArray.empty, ByteArray.empty, ByteArray.empty⟩⟩

/-- The frame decomposition only provides the selector's type. Its key is the
original signing message and untouched tail. Failed parses are totalized. -/
def deviceFrame (width : request.nonce.size = 32) : Scored → DeviceFrame
  | none => fallback request width
  | some ⟨_, obs⟩ =>
    if h : obs.output.request.nonce.size = 32 then
      (signingFrame base date pm obs.output h).choose
    else fallback request width

def observedReplies {T : PublicSHA} (obs : Obs(T)) : Fin 4 → Reply :=
  Fin.lastCases (.inr (projectDeviceTuple profile limbs base.transfer.reps base.transfer.bc fits
    (obs.binding, obs.words))) (fun i => .inl (obs.scalars i))

/-- The original registered verifier, using the observed message digest
and the actual three residues and projected EPH response. -/
def score : Scored → Bool
  | none => false
  | some ⟨T, obs⟩ =>
    nativeAccepts (profile := profile) (deviceCodec base) (Ports(T)) (Dev(T)) p256_order_annihilates
      (fun _ => InnerDigestSigning.p256Representative obs.inner) base.pedersen tomGT tomHT
      (fun _ => true) (fun _ => True) obs.output (observedReplies base date pm fits obs)

local notation "Score" => score (profile := profile) base date pm pairing bp2 fits
local notation "Messages" => scalarMessage base date pm pairing bp2

/-- No additional table agreement is needed to reconstruct the parsed output. -/
def reindex (H : PublicSHA) (env : Octets) (o : Wire(parseAt base H env)) (he : o.output.envelope = env) :
    Wire(H) :=
  { request := o.request
    oneCredential := o.oneCredential
    threePlugins := o.threePlugins
    schema := by
      have names := o.schema
      unfold NamesSchema schemaReplyBytes at names ⊢
      simpa only [parse_schema] using names
    registration := o.registration
    pluginBinding := o.pluginBinding
    output := o.output
    canonicalEnvelope := o.canonicalEnvelope
    scalarResult := o.scalarResult
    scalarRead := by
      have eq : readOriginalScalarPlugins date pm H o.output =
          readOriginalScalarPlugins date pm (parseAt base H env) o.output := by
        unfold readOriginalScalarPlugins
        simp only [he, parse_envelope]
      exact eq.trans o.scalarRead }

theorem observedReplies_exact (T H : PublicSHA) (o : Wire(T)) (i : Fin 4) :
    observedReplies (profile := profile) base date pm fits (Fixed(T,H) o) i =
      publicReply base H shake fits (Address(T) i o) := by
  fin_cases i
  · rfl
  · rfl
  · rfl
  · simp only [observedReplies, fixedObservation, (Tail(T)).sameBytes]
    rfl

local notation "View(" H "," env ")" => parseAt base H env
local notation "Reindex" => reindex base date pm
local notation "Observed(" H "," env "," o ")" => (some (Sigma.mk (View(H,env)) (Fixed(View(H,env),H) o)) : Scored)

private theorem score_slot (H : PublicSHA) (env : Octets) (o : Wire(View(H,env)))
    (he : o.output.envelope = env) (i : Fin 4) :
    let T := View(H,env)
    let obs := Fixed(T,H) o
    nativeCheckAt (profile := profile) (deviceCodec base) (Ports(T)) (Dev(T)) p256_order_annihilates
      (fun _ => InnerDigestSigning.p256Representative obs.inner) base.pedersen tomGT tomHT i o
      (observedReplies base date pm fits obs i) = true ↔
      Pass(H,shake) i (Reindex H env o he) := by
  intro T obs
  unfold obs
  rw [observedReplies_exact]
  fin_cases i
  · rfl
  · rfl
  · rfl
  · let d := Dev(T)
    let codec := deviceCodec base
    let dev := fixedDeviceAnswer H shake profile limbs base.transfer.reps base.transfer.bc fits
      (codec.hashIn (d.statement o) (d.first o))
    have hc := nativeDeviceFS_checks_congr_hash p256_order_annihilates base.pedersen tomGT tomHT
      (fun _ => InnerDigestSigning.p256Representative (H (d.statement o).val)) MsgHash(H)
      (codec.nativeStatement (d.statement o) base.transfer.bx)
      (⟨codec.nativeFirst (d.statement o) (d.first o), d.response o⟩, dev) rfl
    exact iff_of_eq (congrArg (fun b => b = true) hc)

/-- The observed native score is equivalent to all four public checks on
the full-table reindexing. No successful check is built into parsing. -/
theorem score_iff (H : PublicSHA) (env : Octets) (o : Wire(View(H,env))) (he : o.output.envelope = env) :
    Score Observed(H,env,o) = true ↔ ∀ i, Pass(H,shake) i (Reindex H env o he) := by
  simp only [score, nativeAccepts, decide_true, Bool.and_true, Bool.true_and, List.all_eq_true,
    List.mem_finRange, forall_true_left]
  exact forall_congr' (score_slot (profile := profile) base date pm pairing bp2 keyGen key sign issuer
    point nondegenerate shake fits H env o he)

theorem scalarAddress (H : PublicSHA) (env : Octets) (o : Wire(View(H,env)))
    (he : o.output.envelope = env) (i : Fin 3) :
    Address(H) i.castSucc (Reindex H env o he) =
      .inl (mixedScalarDST i, Messages Observed(H,env,o) i) := by
  fin_cases i <;> rfl

theorem deviceAddress (width : request.nonce.size = 32)
    (H : PublicSHA) (env : Octets) (o : Wire(View(H,env))) (he : o.output.envelope = env)
    (hr : o.request = request) :
    Address(H) 3 (Reindex H env o he) =
      .inr (deviceFrame base date pm request width Observed(H,env,o)).key := by
  have hw : o.request.nonce.size = 32 := hr.symm ▸ width
  change _ = (.inr (if h : o.request.nonce.size = 32 then
    (signingFrame base date pm o h).choose else fallback request width).key : Key)
  rw [dite_eq_left hw]
  exact congrArg Sum.inr (signingFrame base date pm o hw).choose_spec

variable (ik : K) (nonce : Nonce)

/-- The four bindings are to the request nonce carried by the original.
The issuer equality follows at the configured public point. -/
theorem accepted_of_checks
    (matched : (key ik).publicKey.point = base.issuer)
    (sampled : request.nonce = encodeNonce nonce)
    (H : PublicSHA) (o : Wire(H)) (original : o.request = request)
    (checks : ∀ i, Pass(H,shake) i o) :
    Good(H) ik nonce Decorate(H,shake,o) := by
  refine ⟨?_, ConfiguredBbsPublicKey.eq_iff_point.mpr (point.trans matched.symm), ?_⟩
  · simp only [nativeAccepts, decide_true, Bool.and_true, Bool.true_and]
    apply List.all_eq_true.mpr
    intro i _
    unfold publicWords
    rw [mixedReply_publicWord]
    exact checks i
  · intro i
    exact (registeredSlotNonce_original base pairing bp2 (Orig(H)) (Wide(H)) date pm
      (originalScalarReads base date pm H) MsgHash(H) (fun _ => true)
      o (Words(H,shake) o) i).trans (congrArg some ((congrArg AnnexPresentationRequest.nonce original).trans sampled))

/-- The scored physical program discharges the single-run reader obligation
for arbitrary prover behavior. Its only registration premises are the issuer
point, the sampled request nonce, and its 32-byte width for the device selector. -/
theorem readback (width : request.nonce.size = 32)
    (matched : (key ik).publicKey.point = base.issuer)
    (sampled : request.nonce = encodeNonce nonce) :
    Readback (profile := profile) base date pm pairing bp2 keyGen key sign issuer point
      nondegenerate encodeNonce shake fits Messages (deviceFrame base date pm request width)
      (decode base date pm request) ClientRun Score ik nonce := by
  intro H
  dsimp only
  rw [client_exact]
  cases emitted : run P H with
  | none => exact fun bad => by cases bad
  | some pair =>
    obtain ⟨env,input⟩ := pair
    simp only [Option.bind]
    cases parsed : Reader(View(H,env)) env input with
    | none => exact fun bad => by cases bad
    | some o =>
      intro accepted
      obtain ⟨hr, he, _⟩ := readRegisteredWireOutput_inputs base date pm (View(H,env)) parsed
      have checks := (score_iff (profile := profile) base date pm pairing bp2 keyGen key sign issuer
        point nondegenerate shake fits H env o he).mp accepted
      let r := Reindex H env o he
      refine ⟨r, ?_, ?_, checks, ?_, ?_⟩
      · change Reader(H) o.output.envelope o.output.presentation = some r
        rw [← hr]
        exact r.read
      · exact accepted_of_checks base date pm pairing bp2 keyGen key sign issuer point nondegenerate
          encodeNonce shake fits request ik nonce matched sampled H r hr checks
      · exact scalarAddress (profile := profile) base date pm pairing bp2 keyGen key sign issuer point
          nondegenerate shake H env o he
      · exact deviceAddress (profile := profile) base date pm pairing bp2 keyGen key sign issuer point
          nondegenerate shake request width H env o he hr


end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire
