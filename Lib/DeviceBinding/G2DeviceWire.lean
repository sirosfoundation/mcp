-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AcceptedConcreteWire
import DeviceBinding.SharedBitWirePrivacy

/-! # The registered EPH proof frame from honest device transcripts -/

namespace DeviceBinding.AcceptedTranscript.G2

open CanonicalFourSlot SharedBitLocalPrivacy SharedBitFSPrivacy SharedBitWirePrivacy
open OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 900000

private theorem octets_append (a b : ByteArray) : octets (a ++ b) = octets a ++ octets b := by
  simp [octets]

private theorem octets_bytes (a : Octets) : octets (bytes a) = a := by
  simp [octets, bytes]

private def p256Wire (p : P256Point) : ByteArray :=
  match p256CanonicalCoordinates p with
  | none => ByteArray.empty
  | some (x, y) => frameSec1Finite x y

private theorem p256Wire_length {p : P256Point} (h : p ≠ 0) : (octets (p256Wire p)).length = 33 := by
  cases p with
  | zero => exact (h rfl).elim
  | some x y hC => simp [p256Wire, p256CanonicalCoordinates, frameSec1Finite, octets_bytes, frameUint_length]

private theorem tomWire_length (p : TomPoint) : (octets (encodeTomCompressed p)).length = 33 := by
  cases p with
  | zero => rfl
  | some x y hC =>
    simp [encodeTomCompressed, tomCanonicalCoordinates, octets_bytes, frameUint_length]

private theorem frameTom_length {n : Nat} (p : Fin n → TomPoint) : (frameTomPointWords p).length = 33 * n := by
  change ((List.ofFn p).flatMap (fun point => octets (encodeTomCompressed point))).length = 33 * n
  have h (xs : List TomPoint) : (xs.flatMap fun point => octets (encodeTomCompressed point)).length = 33 * xs.length := by
    induction xs with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.flatMap_cons, List.length_append, tomWire_length, ih, List.length_cons,
        Nat.mul_add, Nat.mul_one]
      omega
  rw [h, List.length_ofFn]

/-- Canonical Annex point encoders; the empty sentinel is used only for the
unreachable identity nonce point when naming candidates. -/
def registeredDevicePointEncoding : PointEncoding BlsG1 TomPoint where
  p256 := p256Wire
  g1 p := encodeBlsG1Point p.val
  tom := encodeTomCompressed
  readP256 b := if b = ByteArray.empty then some 0 else readP256Compressed b
  readTransferHead b := readTomCompressed (bytes (((octets b).drop 48).take 33))
  p256RoundTrip p := by
    by_cases hz : p = 0
    · subst p
      change (if ByteArray.empty = ByteArray.empty then some (0 : P256Point) else _) = _
      rw [ite_eq_left rfl]
    · have hNonempty : p256Wire p ≠ ByteArray.empty := by
        intro he
        have hs := p256Wire_length hz
        rw [he] at hs
        cases hs
      rw [ite_eq_right hNonempty]
      cases p with
      | zero => exact (hz rfl).elim
      | some x y hp => exact readP256Compressed_of_coordinates rfl
  transferEmpty := by decide
  transferRoundTrip p t rest := by
    rw [octets_append, octets_append, List.append_assoc]
    have hp := encodeBlsG1Point_length p.val
    have ht := tomWire_length t
    rw [← hp, List.drop_left, ← ht, List.take_left, bytes_octets]
    exact readTomCompressed_encode t

private def paPoints (p : PAAnnouncement TomPoint) : Fin 10 → TomPoint :=
  ![p.Ct, p.T1, p.T2, p.T3, p.T4, p.T5, p.T6, p.U1, p.U2, p.U3]

/-- Typed announcement rows in the canonical EPH point order. -/
def deviceTailPoints {limbs reps : Nat} (a : DeviceAnnouncements BlsG1 TomPoint limbs reps) :
    BindingTailPoints BlsG1 TomPoint limbs reps where
  noncePoint := a.noncePoint
  transfers q := let (j, i) := finProdFinEquiv.symm q; (a.transferG1 j i, a.transferTom j i)
  onCurve := Fin.append ![a.onCurve.xSq, a.onCurve.xCube, a.onCurve.ySq] a.onCurve.ann
  link := Fin.append ![a.linkedPoint.1, a.linkedPoint.2] (paPoints a.link)
  scalarMultiplication r :=
    let x := a.sm r
    Fin.append ![x.C_U.1, x.C_U.2, x.C_V.1, x.C_V.2] (paPoints x.pa)

@[simp] theorem deviceTailPoints_announcements {limbs reps : Nat} (a : DeviceAnnouncements BlsG1 TomPoint limbs reps) :
    (deviceTailPoints a).announcements = a.bindingTail := by
  unfold deviceTailPoints BindingTailPoints.announcements DeviceAnnouncements.bindingTail
  simp only [Equiv.symm_apply_apply]
  congr 1
  · cases h : a.onCurve with
    | mk x y z ann =>
      congr 1
      funext i
      fin_cases i <;> rfl

/-- Construct the physical EPH row; the standard writer serializes its exact
unreduced transfer and multiplication response fields. -/
def frameDeviceProof {limbs reps : Nat} (salt : DeviceSignatureSalt)
    (first : DeviceAnnouncements BlsG1 TomPoint limbs reps) (response : DeviceResponses limbs reps) :
    EPHProofFrame limbs reps where
  holderNonce := frameUint 32 salt.val
  noncePoint := octets (p256Wire first.noncePoint)
  tomCommitments := frameTomPointWords first.tom
  transferFirst i := transferPointWord ((deviceTailPoints first).transfers i)
  onCurveFirst := frameTomPointWords (deviceTailPoints first).onCurve
  linkFirst := frameTomPointWords (deviceTailPoints first).link
  roundFirst i := frameTomPointWords ((deviceTailPoints first).scalarMultiplication i)
  responses := response

private theorem tail_flatten {A : Type} {n : Nat} (f : Fin n → A) (row : A → Octets) :
    octets (bytes (List.ofFn (row ∘ f)).flatten) = (List.ofFn f).flatMap row := by
  rw [octets_bytes, ← List.map_ofFn, ← List.flatMap_id, List.flatMap_map]
  rfl

/-- All five hash inputs are the canonical outgoing announcement words. -/
theorem frameDeviceProof_tail {limbs reps : Nat} (salt : DeviceSignatureSalt)
    (a : DeviceAnnouncements BlsG1 TomPoint limbs reps) (r : DeviceResponses limbs reps)
    (hK : a.noncePoint ≠ 0) : ConcreteBindingTailFrame (deviceTailPoints a) (frameDeviceProof salt a r).wire.tail := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases h : a.noncePoint with
    | zero => exact (hK h).elim
    | some x y hp =>
      refine ⟨x.val, y.val, ?_, ?_⟩
      · change p256CanonicalCoordinates a.noncePoint = _
        rw [h]
        rfl
      · change bytes (octets (p256Wire a.noncePoint)) = _
        rw [bytes_octets, h]
        rfl
  · exact tail_flatten (deviceTailPoints a).transfers transferPointWord
  · exact octets_bytes _
  · exact octets_bytes _
  · exact tail_flatten (deviceTailPoints a).scalarMultiplication frameTomPointWords

/-- The non-batched verifier's integer bounds ensure the precise field widths
required by the actual EPH byte reader. -/
theorem frameDeviceProof_fits {cfg : TransferConfig} {stmt : PublicStatement BlsG1}
    {a : DeviceAnnouncements BlsG1 TomPoint stmt.commitments.length cfg.reps}
    {r : DeviceResponses stmt.commitments.length cfg.reps}
    {challenge : ChallengeWords .sharedBit stmt.commitments.length cfg.reps cfg.bc}
    {messageHash : ByteArray → P256Scalar} {Y0 Y1 : BlsG1} {GT HT : TomPoint}
    (salt : DeviceSignatureSalt)
    (verified : ParsedDeviceVerify p256_order_annihilates messageHash Y0 Y1 GT HT cfg stmt a challenge r) :
    (frameDeviceProof salt a r).Fits cfg := by
  refine ⟨frameUint_length .., p256Wire_length verified.noncePointFinite, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact frameTom_length _
  · intro j
    have hp := encodeBlsG1Point_length ((deviceTailPoints a).transfers j).1.val
    have ht := tomWire_length ((deviceTailPoints a).transfers j).2
    change (octets (encodeBlsG1Point ((deviceTailPoints a).transfers j).1.val) ++
      octets (encodeTomCompressed ((deviceTailPoints a).transfers j).2)).length = 81
    rw [List.length_append, hp, ht]
  · intro j i
    refine (verified.transferChecks j i).responseUpper.trans_le ?_
    unfold TransferConfig.upper
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    omega
  · exact frameTom_length _
  · exact frameTom_length _
  · intro i
    exact frameTom_length _
  · intro i
    let _ : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
    exact (verified.smChecks i).alphaCanonical

private def concatWire (xs : List ByteArray) : ByteArray := xs.foldr (· ++ ·) ByteArray.empty

private theorem concatWire_octets (xs : List ByteArray) :
    octets (concatWire xs) = (xs.map octets).flatten := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    change octets (h ++ concatWire t) = _
    rw [octets_append, ih]
    rfl

private theorem concatWire_frame {A : Type} {n : Nat} (f : Fin n → A) (encode : A → ByteArray) :
    concatWire ((List.ofFn f).map encode) = firstBytes (fun i => (octets (encode (f i)), ())) := by
  have h := concatWire_octets ((List.ofFn f).map encode)
  rw [← bytes_octets (concatWire ((List.ofFn f).map encode)), h]
  simp only [firstBytes, List.map_ofFn]
  rfl

private theorem pointsFrame_ofFn {n : Nat} (f : Fin n → TomPoint) :
    concatWire ((List.ofFn f).map encodeTomCompressed) = bytes (frameTomPointWords f) := by
  apply (concatWire_frame f encodeTomCompressed).trans
  apply congrArg bytes
  exact (octets_bytes _).symm.trans (tail_flatten f (fun p => octets (encodeTomCompressed p)))

private theorem onCurvePoints {limbs reps : Nat} (a : DeviceAnnouncements BlsG1 TomPoint limbs reps) :
    List.ofFn (deviceTailPoints a).onCurve = [a.onCurve.xSq, a.onCurve.xCube, a.onCurve.ySq] ++ List.ofFn a.onCurve.ann := by
  change List.ofFn (Fin.append ![a.onCurve.xSq, a.onCurve.xCube, a.onCurve.ySq] a.onCurve.ann) = _
  rw [List.ofFn_fin_append]
  rfl

private theorem linkPoints {limbs reps : Nat} (a : DeviceAnnouncements BlsG1 TomPoint limbs reps) :
    List.ofFn (deviceTailPoints a).link = [a.linkedPoint.1, a.linkedPoint.2, a.link.Ct, a.link.T1, a.link.T2,
      a.link.T3, a.link.T4, a.link.T5, a.link.T6, a.link.U1, a.link.U2, a.link.U3] := rfl

private theorem roundPoints {limbs reps : Nat} (a : DeviceAnnouncements BlsG1 TomPoint limbs reps) (i : SMRound) :
    let x := a.sm i
    List.ofFn ((deviceTailPoints a).scalarMultiplication i) = [x.C_U.1, x.C_U.2, x.C_V.1, x.C_V.2,
      x.pa.Ct, x.pa.T1, x.pa.T2, x.pa.T3, x.pa.T4, x.pa.T5, x.pa.T6, x.pa.U1, x.pa.U2, x.pa.U3] := rfl

/-- The canonical cache key's five tail fields are the exact announcement
bytes used by the registered EPH writer. -/
theorem proofAddress_frameDeviceProof {cfg : TransferConfig} (C : Context BlsG1 TomPoint cfg)
    (salt : DeviceSignatureSalt) (a : DeviceAnnouncements BlsG1 TomPoint C.stmt.commitments.length cfg.reps)
    (r : DeviceResponses C.stmt.commitments.length cfg.reps) :
    proofAddress C (mixedEncoder registeredDevicePointEncoding) salt a =
      .inr (C.message a.tom salt, (frameDeviceProof salt a r).wire.tail) := by
  apply congrArg Sum.inr
  refine Prod.ext (by rfl) ?_
  change tailBytes registeredDevicePointEncoding ⟨C.message a.tom salt, a.noncePoint,
    List.ofFn (deviceTailPoints a).transfers, a.onCurve, a.linkedPoint, a.link, List.ofFn a.sm⟩ = _
  unfold tailBytes EPHProofFrame.wire
  rw [DeviceBindingTailBytes.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (bytes_octets _).symm
  · change concatWire ((List.ofFn (deviceTailPoints a).transfers).map (fun p =>
      encodeBlsG1Point p.1.val ++ encodeTomCompressed p.2)) = _
    rw [concatWire_frame]
    apply congrArg bytes
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext j
    exact octets_append _ _
  · change concatWire (([a.onCurve.xSq, a.onCurve.xCube, a.onCurve.ySq] ++ List.ofFn a.onCurve.ann).map
      encodeTomCompressed) = bytes (frameTomPointWords (deviceTailPoints a).onCurve)
    rw [← onCurvePoints, pointsFrame_ofFn]
  · change concatWire ([a.linkedPoint.1, a.linkedPoint.2, a.link.Ct, a.link.T1, a.link.T2, a.link.T3,
      a.link.T4, a.link.T5, a.link.T6, a.link.U1, a.link.U2, a.link.U3].map encodeTomCompressed) =
      bytes (frameTomPointWords (deviceTailPoints a).link)
    rw [← linkPoints, pointsFrame_ofFn]
  · change concatWire ((List.ofFn a.sm).map (fun x => concatWire
      ([x.C_U.1, x.C_U.2, x.C_V.1, x.C_V.2, x.pa.Ct, x.pa.T1, x.pa.T2, x.pa.T3,
        x.pa.T4, x.pa.T5, x.pa.T6, x.pa.U1, x.pa.U2, x.pa.U3].map encodeTomCompressed))) = _
    rw [concatWire_frame]
    apply congrArg bytes
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    dsimp only
    have hi := roundPoints a i
    dsimp only at hi
    rw [← hi, pointsFrame_ofFn, octets_bytes]
    rfl

/-- The actual device writer takes the selected public view and rejects an
incomplete transcript before constructing its EPH row. -/
def frameDeviceView {limbs : Nat} (cfg : TransferConfig) (view : View BlsG1 TomPoint limbs) :
    Option (EPHProofFrame limbs cfg.reps) := do
  let (salt, K, tr, body) ← view.2
  let first ← tr.entered.getLast?
  let transfer ← tr.selected
  let (oc, link, sm) ← body.responses
  if h : first.length = limbs * cfg.reps ∧ transfer.length = limbs * cfg.reps ∧
      body.rounds.length = 128 ∧ sm.length = 128 then
    let atTransfer (j : Fin limbs) (i : Fin cfg.reps) := finProdFinEquiv (j, i)
    let entry (j : Fin limbs) (i : Fin cfg.reps) := first.get (Fin.cast h.1.symm (atTransfer j i))
    let first : DeviceAnnouncements BlsG1 TomPoint limbs cfg.reps :=
      ⟨K, view.1, fun j i => (entry j i).1, fun j i => (entry j i).2, body.onCurve, body.linked, body.link,
        fun i => body.rounds.get (Fin.cast h.2.2.1.symm i)⟩
    let response : DeviceResponses limbs cfg.reps :=
      ⟨fun j i => transfer.get (Fin.cast h.2.1.symm (atTransfer j i)), oc, link,
        fun i => sm.get (Fin.cast h.2.2.2.symm i)⟩
    pure (frameDeviceProof salt first response)
  else none

/-- The writer returns the exact successful announcements and responses in
protocol order. -/
theorem frameDeviceView_of_accepted {cfg : TransferConfig} (C : Context BlsG1 TomPoint cfg)
    {T : Fin C.stmt.commitments.length → TomPoint} {salt : DeviceSignatureSalt} {K : P256Point}
    {tr : TransferSelectionView BlsG1 TomPoint} {body : BodyView TomPoint} {transfers : List TransferPayload}
    {words : ChallengeWords .sharedBit C.stmt.commitments.length cfg.reps cfg.bc}
    (ok : AcceptedView C T salt K tr transfers body words) (hSelected : tr.selected = some transfers) :
    frameDeviceView cfg (T, some (salt, K, tr, body)) = some (frameDeviceProof salt ok.first ok.response) := by
  let a := ok.first
  let r := ok.response
  let typed : BodyView TomPoint := ⟨a.onCurve, a.linkedPoint, a.link, List.ofFn a.sm,
    some (r.onCurve, r.link, List.ofFn r.sm)⟩
  have hBody : body = typed := by
    cases body with
    | mk oc linked link rounds responses =>
      change BodyView.mk oc linked link rounds responses =
        BodyView.mk a.onCurve a.linkedPoint a.link (List.ofFn a.sm) (some (r.onCurve, r.link, List.ofFn r.sm))
      rw [BodyView.mk.injEq]
      exact ⟨ok.onCurve.symm, ok.linked.symm, ok.link.symm, ok.rounds.symm, ok.responses⟩
  calc
    _ = frameDeviceView cfg (T, some (salt, K, tr, typed)) :=
      congrArg (fun body => frameDeviceView cfg (T, some (salt, K, tr, body))) hBody
    _ = _ := by
      simp only [frameDeviceView, Option.bind_eq_bind, Option.bind_some, hSelected,
        ok.transferFirst, ok.transferResponse, typed, List.length_ofFn, and_self, dite_true, List.get_ofFn,
        ← ok.noncePoint, ← ok.tom]
      simp only [Fin.cast, Fin.eta, Equiv.symm_apply_apply, a, r]
      rfl

/-- The non-aborting branch gives the actual selected signature and transfer
response vector in the public view. -/
theorem view_eq_of_not_aborts {limbs : Nat} {view : View BlsG1 TomPoint limbs}
    (h : ¬ SharedBitFSPrivacy.aborts view) :
    ∃ T salt K tr body transfers, view = (T, some (salt, K, tr, body)) ∧ tr.selected = some transfers := by
  rcases view with ⟨T, _ | ⟨salt, K, tr, body⟩⟩
  · exact (h trivial).elim
  · cases hSelected : tr.selected with
    | none => exact (h hSelected).elim
    | some transfers => exact ⟨T, salt, K, tr, body, transfers, rfl, hSelected⟩

/-- The selected cache answer, physical row and registered first messages all
come from one successful honest execution. -/
theorem realMixed_success_frame {cfg : TransferConfig} (C : Context BlsG1 TomPoint cfg)
    (w : Witness C) (adm : Admitted C w)
    (cache : Socket.Cache Key (MixedChallenge .sharedBit C.stmt.commitments.length cfg.reps cfg.bc))
    (hGT : C.GT ≠ 0) (hBits : cfg.bx = C.stmt.limbBits)
    (hAllowed : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (hCfg : cfg.Valid)
    (hCount : C.stmt.commitments.length = 2 * ((256 + cfg.bx - 1) / cfg.bx))
    {out : Output BlsG1 TomPoint Key cfg C.stmt.commitments.length
      (MixedChallenge .sharedBit C.stmt.commitments.length cfg.reps cfg.bc)}
    (ho : out ∈ support (realMixed registeredDevicePointEncoding C w cache))
    {T : Fin C.stmt.commitments.length → TomPoint} {salt : DeviceSignatureSalt} {K : P256Point}
    {tr : TransferSelectionView BlsG1 TomPoint} {body : BodyView TomPoint} {transfers : List TransferPayload}
    (hview : out.view = (T, some (salt, K, tr, body))) (hselected : tr.selected = some transfers) :
    ∃ (reply : MixedChallenge .sharedBit C.stmt.commitments.length cfg.reps cfg.bc)
      (ok : AcceptedView C T salt K tr transfers body reply.2.2),
      let proof := frameDeviceProof salt ok.first ok.response
      frameDeviceView cfg out.view = some proof ∧ proof.Fits cfg ∧
      ConcreteBindingTailFrame (deviceTailPoints ok.first) proof.wire.tail ∧
      out.entered.getLast? = some (.inr (C.message T salt, proof.wire.tail), reply) ∧
      out.cache (.inr (C.message T salt, proof.wire.tail)) = some reply := by
  obtain ⟨reply, ok, hTrace, hCache⟩ := realProjected_success_verifies C
    (mixedEncoder registeredDevicePointEncoding) (fun answer => answer.2.2)
    w adm cache hGT hBits hAllowed hCfg hCount ho hview hselected
  rw [proofAddress_frameDeviceProof C salt ok.first ok.response, ok.tom] at hTrace hCache
  refine ⟨reply, ok, ?_, frameDeviceProof_fits (stmt := statementAt C T salt) salt ok.verifies,
    frameDeviceProof_tail salt ok.first ok.response ok.verifies.noncePointFinite, hTrace, hCache⟩
  rw [hview]
  exact frameDeviceView_of_accepted C ok hselected

/-- Cast between the creator's commitment count and the fixed protocol
width without altering any native verifier equations. -/
theorem nativeChecks_cast_of_acceptedView {cfg : TransferConfig} (C : Context BlsG1 TomPoint cfg)
    {limbs : Nat} (hlen : C.stmt.commitments.length = limbs)
    {T : Fin C.stmt.commitments.length → TomPoint} {salt : DeviceSignatureSalt} {K : P256Point}
    {tr : TransferSelectionView BlsG1 TomPoint} {body : BodyView TomPoint} {transfers : List TransferPayload}
    (reply : MixedChallenge .sharedBit limbs cfg.reps cfg.bc)
    (ok : AcceptedView C T salt K tr transfers body
      (cast (congrArg (fun n => ChallengeWords .sharedBit n cfg.reps cfg.bc) hlen.symm) reply.2.2))
    (s : DeviceSlotStatement BlsG1 limbs) (hStatement : s.val = statementAt C T salt) :
    nativeDeviceChecks p256_order_annihilates (deviceSignatureRepresentative ∘ C.digest) ⟨C.Y0, C.Y1⟩ C.GT C.HT s
      (⟨cast (congrArg (fun n => DeviceAnnouncements BlsG1 TomPoint n cfg.reps) hlen) ok.first,
        cast (congrArg (fun n => DeviceResponses n cfg.reps) hlen) ok.response⟩, reply.2) := by
  cases hlen
  exact nativeChecks_of_acceptedView C reply ok s hStatement

/-- The original canonical packer commutes with the count transport applied
by a fixed-width presentation writer. -/
theorem frameDeviceView_cast {cfg : TransferConfig} {n limbs : Nat} (hlen : n = limbs)
    (view : View BlsG1 TomPoint n) :
    frameDeviceView cfg (cast (congrArg (View BlsG1 TomPoint) hlen) view) =
      (frameDeviceView cfg view).map (cast (congrArg (fun m => EPHProofFrame m cfg.reps) hlen)) := by
  cases hlen
  change frameDeviceView cfg view = (frameDeviceView cfg view).map id
  cases frameDeviceView cfg view <;> rfl

end DeviceBinding.AcceptedTranscript.G2
