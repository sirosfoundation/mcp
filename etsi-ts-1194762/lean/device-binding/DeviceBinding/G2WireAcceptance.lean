-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2ScalarReadTransport
import DeviceBinding.MixedDecoration

/-! # Re-verification of the honest registered presentation on the same ROM cache -/

open OracleComp OracleSpec Socket Star

namespace DeviceBinding.AcceptedTranscript.G2

open G9 CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

variable {limbs coreCount L k : Nat}
variable {base : BbsEphRequest limbs coreCount L}
variable {date : DateRangePortConfig coreCount} {pm : PolynomialPseudonymPortConfig coreCount k}
variable {ctx : RegisteredFrameContext base date pm}

/-- Canonical proof words of one generated presentation, with bounds checked before framing. -/
structure HonestWire (ctx : RegisteredFrameContext base date pm) where
  words : BbsProofWords (L - ctx.disclosedBytes.length) coreCount
  dateChallenge : BLSScalar
  dateDigits : Fin date.digitCount → BlsG1 × BLSScalar × BLSScalar × BLSScalar
  nym : BlsG1
  pmProof : Pseudonym.Proof BLSScalar k
  nonzeroNym : nym ≠ 0
  differentNym : nym ≠ pm.basePoint
  eph : EPHProofFrame limbs base.transfer.reps
  device : RegisteredDeviceFrame ctx words.commitments eph
  bounds : RegisteredFrameBounds ctx words (frameDateRangeProof dateChallenge dateDigits)
    (framePolynomialPseudonymProof nym pmProof) (octets (eph.encode base.transfer))
  disclosedWidth : ctx.disclosedBytes.length ≤ L
  committedWidth : coreCount ≤ L - ctx.disclosedBytes.length
  canonical : words.Canonical
  domain : BLSScalar
  generators : ((base.generators.Q1 :: List.ofFn base.generators.H).all
      (fun point => point != 0 && point != base.generators.P1)) = true ∧
    (base.generators.Q1 :: List.ofFn base.generators.H).Nodup
  domainRead : base.hashToScalar bbsDomainDst
    (bbsDomainPayload base.scope.issuerKey (frameCredentialHeader L base.scope.issuerSchema) base.generators) = some domain

namespace HonestWire

variable (wire : HonestWire ctx)

def envelope : Octets := ctx.envelope wire.words.commitments

def presentation : ByteArray :=
  ctx.presentation wire.words (frameDateRangeProof wire.dateChallenge wire.dateDigits)
    (framePolynomialPseudonymProof wire.nym wire.pmProof) (octets (wire.eph.encode base.transfer))

def scalarResult (digest : ByteArray → BindingDigest) : OriginalScalarPlugins k :=
  ctx.scalarResult wire.words.commitments digest ⟨wire.dateChallenge, List.ofFn wire.dateDigits⟩ wire.nym wire.pmProof

def bbsStatement : BbsPortStatement L coreCount := ctx.bbsStatement wire.words wire.domain

def deviceKey : Key := .inr (wire.device.message, wire.eph.wire.tail)

def deviceStatement : DeviceSlotStatement BlsG1 limbs :=
  ⟨⟨base.transfer.bx, List.ofFn (fun j => wire.words.commitments (base.layout.layout.position j)),
    wire.device.message⟩, List.length_ofFn⟩

def deviceFirst : DeviceAnnouncements BlsG1 TomPoint limbs base.transfer.reps :=
  wire.device.first.announcements.withTom wire.device.tom

variable (digest : ByteArray → BindingDigest)

local notation "Output" => RegisteredWireOutput base date pm digest
local notation "O" => (fun o : Output => RegisteredWireOutput.original o)
local notation "C" => deviceCodec base
local notation "D" => runtimeDevicePort base O

/-- Projections of the original parser needed for the four local verifier checks. -/
structure Readback (o : Output) : Prop where
  read : readRegisteredWireOutput base date pm digest ctx.request wire.envelope wire.presentation = some o
  nonce : o.request.nonce = ctx.request.nonce
  bbsStatement : BbsPortStatement.ofNative L coreCount o.output.bbs.statement = wire.bbsStatement
  bbsProof : o.output.bbs.proof = wire.words.nativeProof
  scalarResult : o.scalarResult = wire.scalarResult digest
  deviceKey : (C).mixedHashIn ((D).statement o) ((D).first o) = wire.deviceKey
  deviceStatement : (C).nativeStatement ((D).statement o) base.transfer.bx = wire.deviceStatement
  deviceFirst : (C).nativeFirst ((D).statement o) ((D).first o) = wire.deviceFirst
  deviceResponse : (D).response o = wire.eph.responses

/-- Actual framed bytes recover every local operand used by re-verification. -/
theorem readback (schema : NamesSchema ctx.request base.scope.issuerSchema digest) :
    ∃ o : Output, wire.Readback digest o := by
  obtain ⟨o, read, request, scalar, _, proof, _, _, _, _, _, _, message, _, response, key, first,
    _, _, bbs, points⟩ :=
    readRegisteredWireOutput_honest ctx wire.words digest schema wire.dateChallenge wire.dateDigits wire.nym wire.pmProof
      wire.nonzeroNym wire.differentNym wire.eph wire.device wire.bounds wire.disclosedWidth wire.committedWidth
      wire.canonical wire.domain wire.generators wire.domainRead
  refine ⟨o, read, congrArg AnnexPresentationRequest.nonce request, bbs, proof, scalar, key, ?_, first, response⟩
  apply Subtype.ext
  change PublicStatement.mk base.transfer.bx
      (List.ofFn fun j => (DeviceCanonicalCodecs.Stmt.decoded C ((D).statement o)).coreCommitments
        (base.layout.layout.position j))
      ((D).statement o).val = _
  rw [points]
  exact congrArg (PublicStatement.mk base.transfer.bx _) message

end HonestWire

variable (digest : ByteArray → BindingDigest)
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable {profile : Profile} (messageHash : ByteArray → P256Scalar)

local notation "Output" => RegisteredWireOutput base date pm digest
local notation "O" => (fun o : Output => RegisteredWireOutput.original o)
local notation "W" => (fun o : Output => RegisteredWireOutput.width o)
local notation "V" => registeredScalarPorts base pairing bp2 O W date pm (originalScalarReads base date pm digest)
local notation "C" => deviceCodec base
local notation "D" => runtimeDevicePort base O
local notation "S" => setting (profile := profile) C V D p256_order_annihilates messageHash
  base.pedersen tomGT tomHT (fun _ => true)
local notation "keyAt" => keys C V D
local notation "checkAt" => nativeCheckAt (profile := profile) C V D p256_order_annihilates
  messageHash base.pedersen tomGT tomHT
local notation "Answer" => MixedChallenge profile limbs base.transfer.reps base.transfer.bc
local notation "nativeVerdict" => nativeAccepts (profile := profile) C V D p256_order_annihilates messageHash
  base.pedersen tomGT tomHT (fun _ => true) (fun _ => True)

/-- Decode the bytes and run the original G9 four-port verifier with the live shared cache. -/
noncomputable def verifyHonestWire (request : AnnexPresentationRequest) (env : Octets) (input : ByteArray) :
    StateT (Cache Key Answer) ProbComp Bool := do
  match readRegisteredWireOutput base date pm digest request env input with
  | none => pure false
  | some o =>
      let answers ← simulateQ roImpl (collectMixed (fun i => keyAt i o))
      pure (nativeVerdict o (fun i => mixedReply (keyAt i o) (answers i)))

variable (wire : HonestWire ctx)
local notation "R" => BbsEphRequest.bbsPortRequest (atNonce base ctx.request.nonce)
local notation "F" => bbsPortFs R (base.pairingData pairing bp2)
local notation "P" => wire.scalarResult digest
local notation "B" => wire.bbsStatement
local notation "π" => wire.words.nativeProof

/-- The four local acceptance checks, with each generated reply at its own exact challenge key. -/
structure GeneratedSlotChecks (cache : Cache Key Answer) (answers : Fin 4 → Answer) : Prop where
  bbsCache : cache (scalarKey 0 (bbsPortPayload R B ((F).firstMsg B π))) = some (answers 0)
  bbsChecks : (F).accepts B π (bbsScalarView (answers 0).1) = true
  dateCache : cache (scalarKey 1 (date.payload (P).dateStatement
    ((date.fs base.pedersen).firstMsg (P).dateStatement (P).dateProof))) = some (answers 1)
  dateChecks : (date.fs base.pedersen).accepts (P).dateStatement (P).dateProof (bbsScalarView (answers 1).1) = true
  pmCache : cache (scalarKey 2 (pm.payload (P).pseudonymStatement
    ((pm.fs base.pedersen).firstMsg (P).pseudonymStatement (P).pseudonymProof))) = some (answers 2)
  pmChecks : (pm.fs base.pedersen).accepts (P).pseudonymStatement (P).pseudonymProof (bbsScalarView (answers 2).1) = true
  deviceCache : cache wire.deviceKey = some (answers 3)
  deviceChecks : nativeDeviceChecks (cfg := base.transfer) p256_order_annihilates messageHash
    base.pedersen tomGT tomHT wire.deviceStatement (⟨wire.deviceFirst, wire.eph.responses⟩, (answers 3).2)

/-- The original registered verifier accepts the one emitted presentation and every one of its
    four lookups is cached. Re-verification therefore leaves the shared oracle state unchanged. -/
theorem verifyHonestWire_cached (cache : Cache Key Answer) (answers : Fin 4 → Answer)
    (schema : NamesSchema ctx.request base.scope.issuerSchema digest)
    (h : GeneratedSlotChecks digest pairing bp2 messageHash wire cache answers) :
    (verifyHonestWire (date := date) (pm := pm) digest pairing bp2 messageHash ctx.request wire.envelope wire.presentation).run cache =
      pure (true, cache) := by
  obtain ⟨o, readback⟩ := wire.readback digest schema
  have bbs := bbsSlot_transport (profile := profile) pairing bp2 messageHash o ctx.request.nonce B π
    readback.nonce readback.bbsStatement readback.bbsProof
  have dr := dateSlot_transport (profile := profile) pairing bp2 messageHash o P readback.scalarResult
  have pmProof := pseudonymSlot_transport (profile := profile) pairing bp2 messageHash o P readback.scalarResult
  have dk : keyAt 3 o = wire.deviceKey := readback.deviceKey
  have cached (i : Fin 4) : cache (keyAt i o) = some (answers i) := by
    fin_cases i
    · exact (congrArg cache bbs.1).trans h.bbsCache
    · exact (congrArg cache dr.1).trans h.dateCache
    · exact (congrArg cache pmProof.1).trans h.pmCache
    · exact (congrArg cache dk).trans h.deviceCache
  have checks (i : Fin 4) : checkAt i o (mixedReply (keyAt i o) (answers i)) = true := by
    classical
    fin_cases i
    · change checkAt 0 o (mixedReply (keyAt 0 o) (answers 0)) = true
      rw [bbs.1]
      exact (bbs.2 _).trans h.bbsChecks
    · change checkAt 1 o (mixedReply (keyAt 1 o) (answers 1)) = true
      rw [dr.1]
      exact (dr.2 _).trans h.dateChecks
    · change checkAt 2 o (mixedReply (keyAt 2 o) (answers 2)) = true
      rw [pmProof.1]
      exact (pmProof.2 _).trans h.pmChecks
    · change checkAt 3 o (mixedReply (keyAt 3 o) (answers 3)) = true
      rw [dk]
      change decide (nativeDeviceChecks p256_order_annihilates messageHash base.pedersen tomGT tomHT
        ((C).nativeStatement ((D).statement o) base.transfer.bx)
        (⟨(C).nativeFirst ((D).statement o) ((D).first o), (D).response o⟩, (answers 3).2)) = true
      rw [readback.deviceStatement, readback.deviceFirst, readback.deviceResponse]
      exact decide_eq_true h.deviceChecks
  have accepts : (S).accepts (o, answers) answers = true := by
    rw [CanonicalFourSlot.setting_accepts]
    simp [checks]
  have nativeEq : (S).accepts (o, answers) answers =
      nativeVerdict o (fun i => mixedReply (keyAt i o) (answers i)) := by
    rw [CanonicalFourSlot.setting_accepts]
    simp only [nativeAccepts, decide_true, Bool.and_true]
  have nativeAccepted := nativeEq.symm.trans accepts
  simp only [verifyHonestWire, readback.read, StateT.run_bind, StateT.run_pure,
    collectMixed_run_cached _ cache answers cached, pure_bind, nativeAccepted]

end DeviceBinding.AcceptedTranscript.G2
