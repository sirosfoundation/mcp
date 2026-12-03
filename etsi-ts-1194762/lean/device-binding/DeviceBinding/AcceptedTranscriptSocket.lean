-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.AcceptedTranscript
import DeviceBinding.PreNonceAuthentication

namespace DeviceBinding.AcceptedTranscript
open Socket

set_option exponentiation.threshold 1024

variable {G1 Tom Out : Type} {limbs coreCount schemaWidth : Nat} {cfg : TransferConfig}
variable (request : RegisteredRequest limbs coreCount schemaWidth) (nonce : ByteArray)
variable (decodeG1 : ByteArray → Option G1) (decodeTom : ByteArray → Option Tom)
variable (readTail : DeviceBindingTailBytes → Option (DeviceAnnouncementTail G1 Tom limbs cfg.reps))

local notation "C" => codec request nonce decodeG1 decodeTom readTail

/-- The selected parse of a retained statement. Successful parsing is part of
    the statement type, and the executable parser determines the value uniquely. -/
noncomputable def parsedStatement (s : (C).Stmt) : ParsedMessage G1 Tom request :=
  (retainedStatement request nonce decodeG1 decodeTom readTail s).choose

theorem parsedStatement_decoded (s : (C).Stmt) :
    DeviceCanonicalCodecs.Stmt.decoded C s =
      (parsedStatement request nonce decodeG1 decodeTom readTail s).deviceMessage :=
  (retainedStatement request nonce decodeG1 decodeTom readTail s).choose_spec.2

variable [AddCommGroup G1] [Module BLSScalar G1]
variable {I : Issuer BLSScalar G1 schemaWidth} {pg : PedGens G1}

variable (port : ScalarVerifierPort Out)
variable (deviceStatement : port.Stmt → (codec request nonce decodeG1 decodeTom readTail).Stmt)

/-- BBS extraction data and soundness for the core statement projections. -/
structure ParsedCoreProofData (scalarPort : ScalarVerifierPort Out)
    (I : Issuer BLSScalar G1 schemaWidth) (pg : PedGens G1)
    (commitments : scalarPort.Stmt → List G1) (indexes : scalarPort.Stmt → List (Fin schemaWidth)) where
  sg : SigGens G1 schemaWidth
  disclosed : scalarPort.Stmt → List (Fin schemaWidth × BLSScalar)
  domain : scalarPort.Stmt → BLSScalar
  pk : scalarPort.Stmt → I.PK
  extract : scalarPort.Stmt → scalarPort.Proof → scalarPort.Proof → CoreResult BLSScalar G1 schemaWidth
  sound : ∀ k s a b, pk s = I.pk k → scalarPort.fs.TranscriptPair s a b →
    coreHolds sg pg (I.sk k) domain commitments indexes disclosed s (extract s a b)

/-- The projections both come from the retained canonical message of this core statement. -/
abbrev TranscriptCoreData : Type := ParsedCoreProofData port I pg
  (fun s => (parsedStatement request nonce decodeG1 decodeTom readTail (deviceStatement s)).coreCommitments)
  (fun s => (parsedStatement request nonce decodeG1 decodeTom readTail (deviceStatement s)).committedIndexes)

noncomputable def scalarCorePort
    (proofs : TranscriptCoreData (I := I) (pg := pg) request nonce decodeG1 decodeTom readTail port deviceStatement) :
    ScalarCorePort port I pg where
  sg := proofs.sg
  commitments s := (parsedStatement request nonce decodeG1 decodeTom readTail (deviceStatement s)).coreCommitments
  committedIndexes s := (parsedStatement request nonce decodeG1 decodeTom readTail (deviceStatement s)).committedIndexes
  disclosed := proofs.disclosed
  domain := proofs.domain
  pk := proofs.pk
  extract := proofs.extract
  sound := proofs.sound

/-- The device port reads its canonical statement from the same retained BBS record. -/
def devicePort (first : Out → (C).First) (response : Out → DeviceResponses limbs cfg.reps) :
    CanonicalDevicePort C Out where
  statement o := deviceStatement (port.statement o)
  first := first
  response := response

variable (scalar : Fin 3 → ScalarVerifierPort Out)
variable (readDevice : (scalar 0).Stmt → (codec request nonce decodeG1 decodeTom readTail).Stmt)
variable (proofs : TranscriptCoreData (I := I) (pg := pg) request nonce decodeG1 decodeTom readTail (scalar 0) readDevice)
variable (first : Out → (codec request nonce decodeG1 decodeTom readTail).First)
variable (response : Out → DeviceResponses limbs cfg.reps)
variable (plugins : (i : Fin 2) → ScalarPluginPort (scalar i.succ) pg) (ok : Out → Bool)

/-- Build the nonce-scoped verifier ports using the certified transcript reader.
    The remaining scalar proof and verifier equations are provided by their ports. -/
noncomputable def preNonceVerifier : CanonicalFourSlot.PreNonceVerifier G1 Tom Out limbs coreCount
    schemaWidth cfg I pg where
  codec := C
  device := devicePort request nonce decodeG1 decodeTom readTail (scalar 0) readDevice first response
  scalar := scalar
  core := scalarCorePort request nonce decodeG1 decodeTom readTail (scalar 0) readDevice proofs
  plugins := plugins
  ok := ok

local notation "V" => preNonceVerifier request nonce decodeG1 decodeTom readTail scalar readDevice proofs
  first response plugins ok

/-- `hNonce` for a verifier constructed with the external request nonce. -/
theorem preNonceVerifier_nonce : (V).codec.request.nonce = nonce := rfl

/-- `hpositions` holds for every retained statement when the BBS port reads the
    original signed indexes of the checked credential transcript. -/
theorem preNonceVerifier_positions (o : Out) :
    let v := V
    let indexes := v.core.committedIndexes ((v.scalar 0).statement o)
    ∃ hlen : indexes.length = coreCount,
      ∀ j, indexes[(v.codec.request.corePosition j).val]'(by
        simpa only [hlen] using (v.codec.request.corePosition j).isLt) = request.layout.limbsSignedIndex j :=
  ⟨List.length_ofFn, (parsedStatement request nonce decodeG1 decodeTom readTail
    (readDevice ((scalar 0).statement o))).committedIndexes_position⟩

/-- The `coreDecoded` premise of `socket_wired` follows from using one parse
    for the core and device statements. -/
theorem preNonceVerifier_coreDecoded (o : Out) :
    (V).core.commitments (((V).scalar 0).statement o) =
      List.ofFn (DeviceCanonicalCodecs.Stmt.decoded (V).codec ((V).device.statement o)).coreCommitments := by
  change List.ofFn (parsedStatement request nonce decodeG1 decodeTom readTail
    (readDevice ((scalar 0).statement o))).core.commitments =
    List.ofFn (DeviceCanonicalCodecs.Stmt.decoded C (readDevice ((scalar 0).statement o))).coreCommitments
  rw [parsedStatement_decoded]
  rfl

variable [AddCommGroup Tom] [Module TomScalar Tom]

/-- The device slot of the canonical socket is wired by the checked transcript.
    The other scalar slots supply their usual wiring proofs. -/
theorem preNonceVerifier_socket_wired (profile : Profile) (messageHash : ByteArray → P256Scalar)
    (GT HT : Tom)
    (scalarWired : ∀ o, let v := V
      v.ok o = true → ∀ i : Fin 2,
        (∀ b ∈ (v.plugins i).wire o, b < (v.core.commitments ((v.scalar 0).statement o)).length) ∧
          (v.plugins i).meaning.commits ((v.scalar i.succ).statement o) =
            ((v.plugins i).wire o).map (fun b => (v.core.commitments ((v.scalar 0).statement o)).getD b 0)) :
    let v := V
    (CanonicalFourSlot.socket (profile := profile) v.codec v.scalar v.device p256_order_annihilates
      messageHash pg GT HT v.ok v.core v.plugins).Wired :=
  CanonicalFourSlot.socket_wired _ _ _ p256_order_annihilates messageHash pg GT HT _ _ _
    (fun o _ => preNonceVerifier_coreDecoded request nonce decodeG1 decodeTom readTail scalar readDevice
      proofs first response plugins ok o) scalarWired

end DeviceBinding.AcceptedTranscript
