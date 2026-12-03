-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedBitFSPrivacy
import DeviceBinding.CanonicalDeviceKey

/-! # Canonical byte layout of the shared-bit device entry

The packing functions build the A.7.2.9 application proof bytes and the
five unhashed logical binding-tail fields. Group point encoding and its
readback are the concrete codec interface. The digest substitution from an
unhashed logical key to the shared primitive remains a separate experiment.
-/

namespace DeviceBinding.SharedBitWirePrivacy

open SharedBitLocalPrivacy SharedBitFSPrivacy
open OracleComp OracleSpec ENNReal MeasureTheory

variable {G1 Tom : Type} {cfg : TransferConfig}

/-- Point encoders and the projections needed to read a candidate name.
The transfer projection reads the Tom point following the first G1 encoding. -/
structure PointEncoding (G1 Tom : Type) where
  p256 : P256Point → ByteArray
  g1 : G1 → ByteArray
  tom : Tom → ByteArray
  readP256 : ByteArray → Option P256Point
  readTransferHead : ByteArray → Option Tom
  p256RoundTrip : ∀ K, readP256 (p256 K) = some K
  transferEmpty : readTransferHead ByteArray.empty = none
  transferRoundTrip : ∀ K1 K2 rest, readTransferHead ((g1 K1 ++ tom K2) ++ rest) = some K2

/-- Big-endian `I2OSP` at the requested width. The verifier's response bounds
ensure that its canonical inputs fit those widths. -/
def i2osp (width n : Nat) : ByteArray :=
  ⟨(List.ofFn fun i : Fin width => UInt8.ofNat (n / 256 ^ (width - 1 - i.val))).toArray⟩

private def concatBytes (fields : List ByteArray) : ByteArray := fields.foldr (· ++ ·) ByteArray.empty

private def packedTom (codec : PointEncoding G1 Tom) (points : List Tom) : ByteArray :=
  concatBytes (points.map codec.tom)

private def paFirsts (a : PAAnnouncement Tom) : List Tom :=
  [a.Ct, a.T1, a.T2, a.T3, a.T4, a.T5, a.T6, a.U1, a.U2, a.U3]

private def paResponses (z : PAResponse TomScalar) : List TomScalar :=
  [z.t, z.rt, z.f, z.rf, z.e1, z.e2, z.g, z.rg, z.e3, z.v1, z.v2, z.v3]

private def packedScalars (xs : List TomScalar) : ByteArray :=
  concatBytes (xs.map fun x => i2osp 32 x.val)

private def packOnCurve (codec : PointEncoding G1 Tom) (a : OnCurve.First Tom) : ByteArray :=
  packedTom codec ([a.xSq, a.xCube, a.ySq] ++ List.ofFn a.ann)

private def packLink (codec : PointEncoding G1 Tom) (W : Tom × Tom) (a : PAAnnouncement Tom) : ByteArray :=
  packedTom codec ([W.1, W.2] ++ paFirsts a)

private def packRound (codec : PointEncoding G1 Tom) (a : SMFirst Tom) : ByteArray :=
  packedTom codec ([a.C_U.1, a.C_U.2, a.C_V.1, a.C_V.2] ++ paFirsts a.pa)

private def packTransferFirst (codec : PointEncoding G1 Tom) (a : G1 × Tom) : ByteArray :=
  codec.g1 a.1 ++ codec.tom a.2

/-- The nonce point, transfer vector, on-curve, link and SM fields read by the
canonical logical binding digest. They contain no response bytes. -/
def tailBytes (codec : PointEncoding G1 Tom) (frame : Frame G1 Tom) : DeviceBindingTailBytes :=
  ⟨codec.p256 frame.K, concatBytes (frame.transfers.map (packTransferFirst codec)),
    packOnCurve codec frame.onCurve, packLink codec frame.linked frame.link,
    concatBytes (frame.rounds.map (packRound codec))⟩

/-- The verifier's unhashed message and the five canonical binding fields. -/
def logicalEncoder (codec : PointEncoding G1 Tom) : Encoder G1 Tom LogicalDeviceKey where
  address f := (f.message, tailBytes codec f)
  point key := codec.readP256 key.2.noncePoint
  marker key := codec.readTransferHead key.2.transfers
  pointReads f := codec.p256RoundTrip f.K
  markerReads f := by
    change codec.readTransferHead (concatBytes (f.transfers.map (packTransferFirst codec))) = _
    cases h : f.transfers with
    | nil => exact codec.transferEmpty
    | cons x rest => exact codec.transferRoundTrip x.1 x.2 _

private def packTransfer (codec : PointEncoding G1 Tom) (zBytes : Nat)
    (first : G1 × Tom) (reply : TransferPayload) : ByteArray :=
  packTransferFirst codec first ++ i2osp zBytes reply.z ++ i2osp 32 reply.s1.val ++ i2osp 32 reply.s2.val

private def packRoundResponse (codec : PointEncoding G1 Tom) (first : SMFirst Tom)
    (reply : SMResponse TomScalar) : ByteArray :=
  packRound codec first ++ i2osp 32 reply.alpha ++ packedScalars
    ([reply.blindings.1, reply.blindings.2] ++ paResponses reply.pa)

private def packPayload {limbs : Nat} (codec : PointEncoding G1 Tom) (cfg : TransferConfig)
    (T : Fin limbs → Tom) (salt : DeviceSignatureSalt) (K : P256Point)
    (announcements : List (G1 × Tom)) (transfers : List TransferPayload)
    (body : BodyView Tom) (oc : Fin 8 → TomScalar) (link : PAResponse TomScalar)
    (rounds : List (SMResponse TomScalar)) : ByteArray :=
  let zBytes := (cfg.bx + cfg.bc + cfg.bf + 7) / 8
  "EPH".toUTF8.push 1 ++ i2osp 32 salt.val ++ codec.p256 K ++ packedTom codec (List.ofFn T) ++
    concatBytes (announcements.zipWith (packTransfer codec zBytes) transfers) ++
    packOnCurve codec body.onCurve ++ packedScalars (List.ofFn oc) ++
    packLink codec body.linked body.link ++ packedScalars (paResponses link) ++ i2osp 2 128 ++
    concatBytes (body.rounds.zipWith (packRoundResponse codec) rounds)

/-- Output the presentation grammar's successful proof bytes. Exhaustion and
all-transfer failure still produce `none`. The surrounding view retains their
traces for oracle bookkeeping. -/
def encodeView {limbs : Nat} (codec : PointEncoding G1 Tom) (cfg : TransferConfig)
    (view : SharedBitLocalPrivacy.View G1 Tom limbs) : Option ByteArray := do
  let (salt, K, tr, body) ← view.2
  let t ← tr.selected
  let first ← tr.entered.getLast?
  let (oc, link, rounds) ← body.responses
  pure (packPayload codec cfg view.1 salt K first t body oc link rounds)

/-- Pack an already parsed proof using the identical row-major field order. -/
def encodeProof {limbs : Nat} (codec : PointEncoding G1 Tom) (cfg : TransferConfig)
    (salt : DeviceSignatureSalt) (first : DeviceAnnouncements G1 Tom limbs cfg.reps)
    (response : DeviceResponses limbs cfg.reps) : ByteArray :=
  let announcements := List.ofFn fun e : Fin (limbs * cfg.reps) =>
    let (j, i) := finProdFinEquiv.symm e
    (first.transferG1 j i, first.transferTom j i)
  let transfers := List.ofFn fun e : Fin (limbs * cfg.reps) =>
    let (j, i) := finProdFinEquiv.symm e
    response.transfer j i
  let body : BodyView Tom := ⟨first.onCurve, first.linkedPoint, first.link, List.ofFn first.sm, none⟩
  packPayload codec cfg first.tom salt first.noncePoint announcements transfers body response.onCurve response.link
    (List.ofFn response.sm)

variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]

/-- The bytes of a successful view pack exactly the mode-1 proof read back
from that view. No proof response influences the separate binding key. -/
theorem encodeView_eq_proof (codec : PointEncoding G1 Tom) (C : Context G1 Tom cfg)
    {T : Fin C.stmt.commitments.length → Tom} {salt : DeviceSignatureSalt} {K : P256Point}
    {tr : TransferSelectionView G1 Tom} {transfers : List TransferPayload} {body : BodyView Tom}
    {words : ChallengeWords .sharedBit C.stmt.commitments.length cfg.reps cfg.bc}
    (hSelected : tr.selected = some transfers) (ok : AcceptedView C T salt K tr transfers body words) :
    encodeView codec cfg (T, some (salt, K, tr, body)) = some (encodeProof codec cfg salt ok.first ok.response) := by
  let first := ok.first
  let response := ok.response
  have hFirst := ok.transferFirst
  have hResponses := ok.responses
  have hT : T = first.tom := ok.tom.symm
  have hK : K = first.noncePoint := ok.noncePoint.symm
  have hc : body.onCurve = first.onCurve := ok.onCurve.symm
  have hW : body.linked = first.linkedPoint := ok.linked.symm
  have hLink : body.link = first.link := ok.link.symm
  have hRounds : body.rounds = List.ofFn first.sm := ok.rounds.symm
  have hTransfer : transfers = List.ofFn fun e : Fin (C.stmt.commitments.length * cfg.reps) =>
      let (j, i) := finProdFinEquiv.symm e
      response.transfer j i := ok.transferResponse
  change (tr.selected.bind fun ts => tr.entered.getLast?.bind fun anns =>
    body.responses.bind fun rs => some (packPayload codec cfg T salt K anns ts body rs.1 rs.2.1 rs.2.2)) =
    some (encodeProof codec cfg salt first response)
  rw [hSelected, Option.bind_some, hFirst, Option.bind_some, hResponses, Option.bind_some]
  unfold encodeProof packPayload
  simp only [hT, hK, hc, hW, hLink, hRounds, hTransfer]
  rfl

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
/-- At the parser boundary, the bytes emitted in the successful view
refer to the same canonical root address and reconstruct the same first
message. The codec supplies the stated readback at its actual byte input. -/
theorem proofAddress_eq_canonical (point : PointEncoding G1 Tom) (C : Context G1 Tom cfg)
    {coreCount : Nat} (parser : DeviceCanonicalCodecs G1 Tom C.stmt.commitments.length cfg.reps coreCount)
    (salt : DeviceSignatureSalt) (a : DeviceAnnouncements G1 Tom C.stmt.commitments.length cfg.reps)
    (s : parser.Stmt) (f : parser.First)
    (hMessage : s.val = C.message a.tom salt)
    (hBytes : f.val = (proofAddress C (logicalEncoder point) salt a).2)
    (hT : (DeviceCanonicalCodecs.Stmt.decoded parser s).tom = a.tom)
    (hRead : parser.readTail f.val = some a.bindingTail) :
    parser.hashIn s f = proofAddress C (logicalEncoder point) salt a ∧ parser.nativeFirst s f = a :=
  ⟨Prod.ext hMessage hBytes, parser.nativeFirst_of_decoding s f a hT hRead⟩

/-- A successful simulated application payload encodes the exact accepted
proof, and its canonical address retrieves the programmed raw reply. -/
theorem sim_success_bytes (codec : PointEncoding G1 Tom) (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384)
    (cache : Socket.Cache LogicalDeviceKey (RawDeviceAnswer C.stmt.commitments.length cfg.reps))
    (hGT : C.GT ≠ 0) (hBits : cfg.bx = C.stmt.limbBits)
    (hAllowed : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (hCfg : cfg.Valid)
    (hCount : C.stmt.commitments.length = 2 * ((256 + cfg.bx - 1) / cfg.bx))
    {out : Output G1 Tom LogicalDeviceKey cfg C.stmt.commitments.length}
    (ho : out ∈ support (sim C hb (logicalEncoder codec) cache))
    {T : Fin C.stmt.commitments.length → Tom} {salt : DeviceSignatureSalt} {K : P256Point}
    {tr : TransferSelectionView G1 Tom} {body : BodyView Tom} {transfers : List TransferPayload}
    (hview : out.view = (T, some (salt, K, tr, body))) (hselected : tr.selected = some transfers) :
    ∃ (reply : RawDeviceAnswer C.stmt.commitments.length cfg.reps)
      (ok : AcceptedView C T salt K tr transfers body (words C hb reply)),
      encodeView codec cfg out.view = some (encodeProof codec cfg salt ok.first ok.response) ∧
      out.cache (proofAddress C (logicalEncoder codec) salt ok.first) = some reply := by
  obtain ⟨reply, ok, _, hreply⟩ := SharedBitFSPrivacy.sim_success_verifies C hb (logicalEncoder codec) cache
    hGT hBits hAllowed hCfg hCount ho hview hselected
  refine ⟨reply, ok, ?_, hreply⟩
  rw [hview]
  exact encodeView_eq_proof codec C hselected ok

/-- Project the full native comparison to successful A.7.2.9 proof bytes or
failure and an arbitrary observer of the programmed native state. -/
theorem proofBytes_observer_tv {Observed : Type} [MeasurableSpace Observed]
    (codec : PointEncoding G1 Tom) (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384)
    (w : Witness C) (adm : Admitted C w) (hHT : C.HT ≠ 0) (hEntries : 0 < C.stmt.commitments.length * cfg.reps)
    (cache : Socket.Cache LogicalDeviceKey (RawDeviceAnswer C.stmt.commitments.length cfg.reps))
    (prior : List LogicalDeviceKey) (hprior : ∀ a, (cache a).isSome → a ∈ prior)
    (observe : Option ByteArray → Socket.Cache LogicalDeviceKey (RawDeviceAnswer C.stmt.commitments.length cfg.reps) →
      ProbComp Observed) :
    let k (out : Output G1 Tom LogicalDeviceKey cfg C.stmt.commitments.length) :=
      observe (encodeView codec cfg out.view) out.cache
    measureETVDist (real C hb (logicalEncoder codec) w cache >>= k) (sim C hb (logicalEncoder codec) cache >>= k) ≤
      rootLoss C prior.length + (C.cap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) +
        128 * (2 / ((p256Order - 1 : Nat) : ℝ≥0∞))) := by
  exact real_sim_observer_tv C hb (logicalEncoder codec) w adm hHT hEntries cache prior hprior _

end DeviceBinding.SharedBitWirePrivacy
