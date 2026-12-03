-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AcceptedWireResponse

/-! # Registered authentication with wire-decoded device responses

A parser success produces the statement selector, first message and response
ports consumed by the device verifier. The core extractor and the two other
scalar slots remain parameters of this instantiation.
-/
namespace DeviceBinding.AcceptedTranscript
open OracleComp OracleSpec ENNReal Socket CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

variable {G1 Tom Out Nonce State : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable {request : RegisteredRequest limbs coreCount L} {nonce : ByteArray}
variable {g1 : ByteArray → Option G1} {tom : ByteArray → Option Tom}

local notation "codecAt" => bindingCodec (reps := cfg.reps) request nonce g1 tom

/-- A wire-decoded proof at the signing preimage selected by the BBS entry. -/
structure CheckedEPH (cfg : TransferConfig) (request : RegisteredRequest limbs coreCount L)
    (nonce : ByteArray) (g1 : ByteArray → Option G1) (tom : ByteArray → Option Tom)
    (s : (bindingCodec (reps := cfg.reps) request nonce g1 tom).Stmt) where
  proof : ByteArray
  first : (bindingCodec (reps := cfg.reps) request nonce g1 tom).First
  responses : DeviceResponses limbs cfg.reps
  parsed : retainEPH cfg request nonce g1 tom s.val proof = some (s, first, responses)

/-- Given the checked credential statement, read the device wire proof and
verify the two parsed statements coincide. A successful retain already
determines the statement bytes, as proved below. -/
def checkEPH (s : (codecAt).Stmt) (proof : ByteArray) : Option (CheckedEPH cfg request nonce g1 tom s) :=
  match h : retainEPH cfg request nonce g1 tom s.val proof with
  | none => none
  | some (s', a, z) => if hs : s'.val = s.val then
      some ⟨proof, a, z, (Subtype.ext hs) ▸ h⟩ else none

/-- `checkEPH` accepts precisely those header/response tuples which the
retained-key reader accepts for the exact credential preimage. -/
theorem checkEPH_complete (s : (codecAt).Stmt) (proof : ByteArray)
    {s' : (codecAt).Stmt} {a : (codecAt).First} {z : DeviceResponses limbs cfg.reps}
    (h : retainEPH cfg request nonce g1 tom s.val proof = some (s',a,z)) :
    ∃ checked, checkEPH s proof = some checked ∧ checked.first = a ∧ checked.responses = z := by
  obtain ⟨_, _, _, _, _, _, addr, _⟩ := retainEPH_binding h
  have same : s'.val = s.val := congrArg Prod.fst addr
  unfold checkEPH
  split
  next hnone => rw [hnone] at h; cases h
  next s₀ a₀ z₀ hread =>
    rw [h] at hread
    cases hread
    simp [same]

variable [AddCommGroup G1] [Module BLSScalar G1] {I : Issuer BLSScalar G1 L} {pg : PedGens G1}

structure WirePorts (I : Issuer BLSScalar G1 L) (pg : PedGens G1) (cfg : TransferConfig)
    (request : RegisteredRequest limbs coreCount L) (nonce : ByteArray)
    (g1 : ByteArray → Option G1) (tom : ByteArray → Option Tom) (Out : Type) where
  scalar : Fin 3 → ScalarVerifierPort Out
  statement : (scalar 0).Stmt → (bindingCodec (reps := cfg.reps) request nonce g1 tom).Stmt
  bbs : TranscriptCoreData (I := I) (pg := pg) request nonce g1 tom
    (readBindingTail readP256Compressed g1 tom) (scalar 0) statement
  wire : (o : Out) → CheckedEPH cfg request nonce g1 tom (statement ((scalar 0).statement o))
  plugins : (i : Fin 2) → ScalarPluginPort (scalar i.succ) pg
  acceptable : Out → Bool

def WirePorts.retained (p : WirePorts I pg cfg request nonce g1 tom Out) :
    RetainedPorts I pg cfg request nonce g1 tom Out :=
  ⟨p.scalar, p.statement, p.bbs, fun o => (p.wire o).first,
    fun o => (p.wire o).responses, p.plugins, p.acceptable⟩

/-- The responses used by the socket are those decoded from the original EPH
proof. The five bytestring fields hashed with the credential preimage come
from that identical proof. -/
theorem WirePorts.verifierReads (p : WirePorts I pg cfg request nonce g1 tom Out) (o : Out) :
    let v := p.retained.verifier
    let s := v.device.statement o
    ∃ eph fields, readEPH limbs cfg (p.wire o).proof = some eph ∧
      readMessageFields s.val = some fields ∧ fields.nh = eph.holderNonce ∧
      fields.tom = eph.tomCommitments ∧ v.codec.hashIn s (v.device.first o) = (s.val, eph.tail) ∧
      v.device.response o = eph.responses :=
  retainEPH_binding (p.wire o).parsed

/-- Read the outer context and selected credential from the same retained
    statement used by both the device and core verifier ports. -/
theorem WirePorts.verifierReadsCredential (p : WirePorts I pg cfg request nonce g1 tom Out)
    (o : Out) :
    let v := p.retained.verifier
    let s := v.device.statement o
    ∃ parsed selected, readParsedMessage request g1 tom s.val = some parsed ∧
      readSelectedCredential request.credentialIndex
        (octets (DeviceCanonicalCodecs.Stmt.decoded v.codec s).env) = some selected ∧
      readCore g1 L coreCount selected.credential.core = some parsed.core ∧
      v.core.commitments ((v.scalar 0).statement o) = parsed.coreCommitments := by
  let s := p.statement ((p.scalar 0).statement o)
  have hr := retainedStatement_selectedCredential request nonce g1 tom
    (readBindingTail readP256Compressed g1 tom) s
  obtain ⟨parsed, selected, hparse, hselect, hcore⟩ := hr
  refine ⟨parsed, selected, hparse, hselect, hcore, ?_⟩
  let found := parsedStatement request nonce g1 tom (readBindingTail readP256Compressed g1 tom) s
  have hfound : readParsedMessage request g1 tom s.val = some found :=
    (retainedStatement request nonce g1 tom (readBindingTail readP256Compressed g1 tom) s).choose_spec.1
  have heq : found = parsed := Option.some.inj (hfound.symm.trans hparse)
  change found.coreCommitments = parsed.coreCommitments
  rw [heq]

/-- Restrict the same wire verifier to the independently supplied request
    context and the encoded public key used by its BBS core port. -/
def WirePorts.withCredentialScope (p : WirePorts I pg cfg request nonce g1 tom Out)
    (context : ByteArray) (encodeIssuer : I.PK → ByteArray) :
    WirePorts I pg cfg request nonce g1 tom Out :=
  let acceptable (o : Out) :=
    let scalarStatement := (p.scalar 0).statement o
    let issuerPk := encodeIssuer (p.bbs.pk scalarStatement)
    let message := (p.statement scalarStatement).val
    p.acceptable o && checkCredentialScope request.credentialIndex context issuerPk message
  { p with acceptable := acceptable }

theorem WirePorts.credentialScope_readback (p : WirePorts I pg cfg request nonce g1 tom Out)
    (context : ByteArray) (encodeIssuer : I.PK → ByteArray) (k : I.K) (o : Out)
    (haccept : (p.withCredentialScope context encodeIssuer).acceptable o = true)
    (hkey : p.bbs.pk ((p.scalar 0).statement o) = I.pk k) :
    let s := p.statement ((p.scalar 0).statement o)
    ∃ fields selected, readMessageFields s.val = some fields ∧
      readSelectedCredential request.credentialIndex fields.env = some selected ∧
      bytes selected.context = context ∧ bytes selected.credential.issuerPk = encodeIssuer (I.pk k) := by
  have h := (Bool.and_eq_true_iff.mp haccept).2
  rw [hkey] at h
  exact checkCredentialScope_spec.mp h

theorem WirePorts.credentialScope_scalarWired (p : WirePorts I pg cfg request nonce g1 tom Out)
    (context : ByteArray) (encodeIssuer : I.PK → ByteArray) (hwired : p.retained.ScalarWired) :
    (p.withCredentialScope context encodeIssuer).retained.ScalarWired := by
  intro o h i
  exact hwired o (Bool.and_eq_true_iff.mp h).1 i

/-- When the wire port uses the produced statement and proof, its canonical
    environment is obtained by construction. -/
theorem WirePorts.producedEnvelope (p : WirePorts I pg cfg request nonce g1 tom Out) (o : Out)
    (outer : EnvelopeReadback)
    (h : retainAnnexEPH cfg request nonce g1 tom outer (p.wire o).proof =
      some (p.statement ((p.scalar 0).statement o), (p.wire o).first, (p.wire o).responses)) :
    let v := p.retained.verifier
    octets (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).env =
      frameEnvelope outer :=
  (retainAnnexEPH_envelope h).2

/-- Even when a wire port receives the original message as bytes, its
    successful reader determines the exact outer frame and selected entry. -/
theorem WirePorts.verifierReadsReframedCredential (p : WirePorts I pg cfg request nonce g1 tom Out)
    (o : Out) :
    let v := p.retained.verifier
    let env := octets (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).env
    ∃ outer : EnvelopeReadback, ∃ selected : SelectedCredential, ∃ entry : Octets,
      readSelectedCredential request.credentialIndex env = some selected ∧
      readEnvelope env = some outer ∧ frameEnvelope outer = env ∧
      outer.context = selected.context ∧ outer.credentials[request.credentialIndex]? = some entry ∧
      readCredentialFields entry = some selected.credential ∧ frameCredential selected.credential = entry := by
  obtain ⟨_, selected, _, hselected, _, _⟩ := p.verifierReadsCredential o
  obtain ⟨outer, entry, hout, hctx, hentry, hcred⟩ := readSelectedCredential_origin hselected
  exact ⟨outer, selected, entry, hselected, hout, readEnvelope_reframe hout,
    hctx, hentry, hcred, readCredentialFields_reframe hcred⟩

/-- When the Annex verifier's canonical envelope is the one retained by the
    wire port, read back its independently constructed header and the typed
    disclosures and issuer key used by the BBS port at the selected statement. -/
theorem WirePorts.verifierReadsBbsInputs (p : WirePorts I pg cfg request nonce g1 tom Out)
    (o : Out) (encodeIssuer : I.PK → ByteArray) (schema committed points : Octets)
    (outer : EnvelopeReadback)
    (hwidth : L < 256 ^ 2) (hcount : outer.credentials.length < 256)
    (hcontext : outer.context.length < 256 ^ 4)
    (hentries : ∀ entry ∈ outer.credentials, entry.length < 256 ^ 4)
    (horder : (p.bbs.disclosed ((p.scalar 0).statement o)).Pairwise
      (fun left right => left.1 < right.1))
    (hentry : let s := (p.scalar 0).statement o
      outer.credentials[request.credentialIndex]? = some (frameCredential
        (credentialFromBbsInputs (octets (encodeIssuer (p.bbs.pk s))) schema
          (p.bbs.disclosed s) committed points)))
    (hcanonical : let v := p.retained.verifier
      octets (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).env =
        frameEnvelope outer) :
    let v := p.retained.verifier
    let s := (v.scalar 0).statement o
    ∃ selected,
      readSelectedCredential request.credentialIndex
        (octets (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).env) = some selected ∧
      selected.context = outer.context ∧ selected.credential.issuerPk = octets (encodeIssuer (v.core.pk s)) ∧
      selected.credential.header = frameCredentialHeader L schema ∧
      readCredentialHeader selected.credential.header = some (L, schema) ∧
      readDisclosures L selected.credential.disclosed = some (v.core.disclosed s) := by
  let s := (p.scalar 0).statement o
  let c := credentialFromBbsInputs (octets (encodeIssuer (p.bbs.pk s))) schema
    (p.bbs.disclosed s) committed points
  have hlen : (frameCredential c).length < 256 ^ 4 := hentries _ (List.mem_of_getElem? hentry)
  have hout := readEnvelope_frame outer hcount hcontext hentries
  have hin := readCredentialFields_frame_of_length c hwidth hlen
  have hheader : (frameCredentialHeader L schema).length < 256 ^ 4 :=
    (frameCredential_header_length_le c).trans_lt hlen
  refine ⟨⟨outer.context, c⟩, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · rw [hcanonical]
    exact readSelectedCredential_frame hentry hout hin
  · exact readCredentialHeader_frame_of_length L schema hwidth hheader
  · exact readDisclosures_frame (p.bbs.disclosed s) hwidth.le horder

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
variable [AddCommGroup Tom] [Module TomScalar Tom] [DecidableEq G1] [DecidableEq Tom] [SampleableType Nonce]

/-- Authentication of parsed EPH proofs of a registered honest randomized
device using the shared digest and separate derived challenge oracles. -/
theorem parsedWireSharedDeviceAuthentication (GT HT : Tom) (valid : cfg.Valid)
    (encodeNonce : Nonce ↪ ByteArray)
    (layout : ∀ n : Nonce, WirePorts I pg cfg request (encodeNonce n) g1 tom Out)
    (scalarWired : ∀ n, (layout n).retained.ScalarWired)
    (k : I.K) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (P : State → Nonce → SharedDeviceProver limbs cfg.reps Out)
    (qMsg qBinding qG qScalar T per : Nat) (hT : 0 < T)
    (hm : ∀ (d : {s : P256Scalar // s ≠ 0}) st n, IsQueryBoundP (P st n (d.val • p256Generator))
      (fun t => InnerDigestNative.bridgeCost (limbs := limbs) (reps := cfg.reps) true t = true) qMsg)
    (hB : ∀ (d : {s : P256Scalar // s ≠ 0}) st n, IsQueryBoundP (P st n (d.val • p256Generator))
      (fun t => InnerDigestNative.sourceCost (limbs := limbs) (reps := cfg.reps) .binding t = true) qBinding)
    (hG : ∀ (d : {s : P256Scalar // s ≠ 0}) st n, IsQueryBoundP (P st n (d.val • p256Generator))
      (fun t => InnerDigestNative.sourceCost (limbs := limbs) (reps := cfg.reps) .derivation t = true) qG)
    (hS : ∀ (d : {s : P256Scalar // s ≠ 0}) st n, IsQueryBoundP (P st n (d.val • p256Generator))
      (fun t => InnerDigestNative.sourceCost (limbs := limbs) (reps := cfg.reps) .scalar t = true) qScalar)
    (hp : ∀ (d : {s : P256Scalar // s ≠ 0}) st n, IsQueryBoundP (P st n (d.val • p256Generator))
      (fun t => InnerDigestNative.sourceCost (limbs := limbs) (reps := cfg.reps) .signing t = true) per)
    (fallback : ByteArray) :
    let verifier := fun n => (layout n).retained.verifier
    let signedIndex := request.layout.limbsSignedIndex
    let q := qBinding + qScalar
    let source := fun d => (preNonceDraw I k (d.val • p256Generator) signedIndex (signingKeyEnrollment cfg.bx width d).issuedLimbs pre : ProbComp ((State × List (Fin L → BLSScalar)) × Nonce)) >>= fun z =>
      sharedPreNonceVerify (profile := profile) pg GT HT (verifier z.2) valid (layout z.2).retained.digestTail
        (P z.1.1 z.2) d.val k request.deviceAttribute.bits (encodeNonce z.2)
    let breaks := registeredSharedBreakOpen (profile := profile) pg GT HT valid verifier k width signedIndex pre P q
    let strong := registeredSharedStrongOpen (profile := profile) pg GT HT valid verifier k width signedIndex pre P q T fallback
    let lazyTrial := fun pc : OracleComp DigestWorld Bool => Signing.Table.run (fun _ => $ᵗ BindingDigest) pc (fun _ => none)
    Pr{let b ← Signing.sampleSigningKey P256Scalar >>= source}[b = true] ≤
      Pr{let b ← lazyTrial breaks}[b = true] +
      (((q + 8) * fourEll profile limbs cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card (MixedChallenge profile limbs cfg.reps cfg.bc) +
        (T * per : Nat) * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) +
        (1 + (q + 8 : ℝ≥0∞)) / (T : ℝ≥0∞)) +
      Pr{let b ← lazyTrial strong}[b = true] +
      ((qBinding + 1) * (qBinding + 1 + qG) : ℝ≥0∞) / Fintype.card BindingDigest +
      ((qMsg + 1) * (qMsg + 1 + (qBinding + 1)) : ℝ≥0∞) / Fintype.card BindingDigest :=
  retainedSharedDeviceAuthentication (profile := profile) GT HT valid encodeNonce
    (fun n => (layout n).retained) scalarWired k width pre P qMsg qBinding qG qScalar T per
    hT hm hB hG hS hp fallback

end DeviceBinding.AcceptedTranscript
