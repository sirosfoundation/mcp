-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AcceptedDigestTail
import DeviceBinding.AcceptedTranscriptSocket

/-! # Authentication over the retained credential and device fields

The external nonce, signed limb indices, shared core/device commitments and
five binding-hash fields are recovered by the parser. Other scalar verifiers
still supply their semantics and wiring. The proof concerns the Lean reader
and ideal hash interfaces. The corresponding ACL2 theorem starts from the
Annex presentation verifier's acceptance and reads its original bytes.
-/
namespace DeviceBinding.AcceptedTranscript

open OracleComp OracleSpec ENNReal Socket CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
variable {G1 Tom Out Nonce State : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [DecidableEq G1] [DecidableEq Tom] [SampleableType Nonce]
variable {I : Issuer BLSScalar G1 L} {pg : PedGens G1}
variable {request : RegisteredRequest limbs coreCount L} {nonce : ByteArray}
variable {g1 : ByteArray → Option G1} {tom : ByteArray → Option Tom}

/-- A registered attribute matches the verifier configuration when its own
limb width matches and the request carries the canonical parameters. -/
theorem RegisteredRequest.deviceRegistration (request : RegisteredRequest limbs coreCount L)
    (profile : Profile) (cfg : TransferConfig) (valid : cfg.Valid)
    (bitsMatch : request.deviceAttribute.bits = cfg.bx)
    (paramsMatch : request.params = deviceParamsBytes profile cfg) :
    DeviceRegistrationMatches request.deviceAttribute.bits limbs request.params profile cfg :=
  ⟨bitsMatch, bitsMatch ▸ request.deviceAttribute.bitsAllowed,
    bitsMatch ▸ request.deviceAttribute.limbCount, valid, paramsMatch⟩

local notation "reader" => readBindingTail (limbs := limbs) (reps := cfg.reps) readP256Compressed g1 tom
local notation "codecAt" => bindingCodec (reps := cfg.reps) request nonce g1 tom

/-- Scalar ports, first-message selection, and response semantics at one
verifier request. The core and the device refer to the same parsed statement. -/
structure RetainedPorts (I : Issuer BLSScalar G1 L) (pg : PedGens G1) (cfg : TransferConfig)
    (request : RegisteredRequest limbs coreCount L) (nonce : ByteArray)
    (g1 : ByteArray → Option G1) (tom : ByteArray → Option Tom) (Out : Type) where
  scalar : Fin 3 → ScalarVerifierPort Out
  statement : (scalar 0).Stmt → (bindingCodec (reps := cfg.reps) request nonce g1 tom).Stmt
  bbs : TranscriptCoreData (I := I) (pg := pg) request nonce g1 tom
    (readBindingTail readP256Compressed g1 tom) (scalar 0) statement
  first : Out → (bindingCodec (reps := cfg.reps) request nonce g1 tom).First
  responses : Out → DeviceResponses limbs cfg.reps
  plugins : (i : Fin 2) → ScalarPluginPort (scalar i.succ) pg
  acceptable : Out → Bool

variable (ports : RetainedPorts I pg cfg request nonce g1 tom Out)

noncomputable def RetainedPorts.verifier : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg :=
  preNonceVerifier request nonce g1 tom reader ports.scalar ports.statement ports.bbs
    ports.first ports.responses ports.plugins ports.acceptable

omit [AddCommGroup Tom] [Module TomScalar Tom] [DecidableEq G1] [DecidableEq Tom] in
private theorem RetainedPorts.tailExists (o : Out) :
    ∃! t : BindingTail limbs cfg.reps, BindingTail.toBytes limbs cfg.reps t = (ports.first o).val :=
  wireTail_digest_preimage ((codecAt).first_decodes (ports.first o))

noncomputable def RetainedPorts.digestTail : ParsedBindingTail pg ports.verifier where
  tail o := (ports.tailExists o).exists.choose
  sameBytes o := (ports.tailExists o).exists.choose_spec

/-- The outstanding wiring obligations belong to the two scalar plugins. -/
def RetainedPorts.ScalarWired : Prop :=
  ∀ o, ports.acceptable o = true → ∀ i : Fin 2,
    (∀ b ∈ (ports.plugins i).wire o, b < (ports.verifier.core.commitments ((ports.scalar 0).statement o)).length) ∧
    (ports.plugins i).meaning.commits ((ports.scalar i.succ).statement o) =
      ((ports.plugins i).wire o).map (fun b => (ports.verifier.core.commitments ((ports.scalar 0).statement o)).getD b 0)

omit [DecidableEq G1] [DecidableEq Tom] in
private theorem RetainedPorts.wired (h : ports.ScalarWired) (profile : Profile) (msgHash : ByteArray → P256Scalar) (gt ht : Tom) :
    let v := ports.verifier
    (socket (profile := profile) v.codec v.scalar v.device p256_order_annihilates msgHash pg gt ht v.ok v.core v.plugins).Wired :=
  preNonceVerifier_socket_wired request nonce g1 tom reader ports.scalar ports.statement ports.bbs
    ports.first ports.responses ports.plugins ports.acceptable profile msgHash gt ht h

/-- The shared-digest authentication bound for a verifier assembled from
the retained wire fields. Nonce equality, device wiring, signed-index
selection and reconstruction of the hash tail are discharged here. -/
theorem retainedSharedDeviceAuthentication (GT HT : Tom) (valid : cfg.Valid)
    (encodeNonce : Nonce ↪ ByteArray)
    (layout : ∀ n : Nonce, RetainedPorts I pg cfg request (encodeNonce n) g1 tom Out)
    (scalarWired : ∀ n, (layout n).ScalarWired)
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
    let verifier := fun n => (layout n).verifier
    let signedIndex := request.layout.limbsSignedIndex
    let q := qBinding + qScalar
    let source := fun d => (preNonceDraw I k (d.val • p256Generator) signedIndex (signingKeyEnrollment cfg.bx width d).issuedLimbs pre : ProbComp ((State × List (Fin L → BLSScalar)) × Nonce)) >>= fun z =>
      sharedPreNonceVerify (profile := profile) pg GT HT (verifier z.2) valid (layout z.2).digestTail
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
      ((qMsg + 1) * (qMsg + 1 + (qBinding + 1)) : ℝ≥0∞) / Fintype.card BindingDigest := by
  let verifier := fun n => (layout n).verifier
  refine randomKeySharedDeviceAuthentication_lazy (profile := profile) pg GT HT valid verifier
    (fun n => (layout n).digestTail) encodeNonce (fun _ => rfl) k request.deviceAttribute.bits width
    request.layout.limbsSignedIndex
    ?_ ?_ pre P qMsg qBinding qG qScalar T per hT hm hB hG hS hp fallback
  · intro digests n
    exact (layout n).wired (scalarWired n) profile _ GT HT
  · intro n o
    dsimp only
    intro _ _
    let p := layout n
    exact preNonceVerifier_positions request (encodeNonce n) g1 tom _ p.scalar p.statement p.bbs
      p.first p.responses p.plugins p.acceptable o

end DeviceBinding.AcceptedTranscript
