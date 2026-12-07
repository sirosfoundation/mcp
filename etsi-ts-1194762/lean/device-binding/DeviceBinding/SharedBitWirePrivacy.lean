-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedBitFSPrivacy
import DeviceBinding.CanonicalFourSlot

/-! # Canonical byte layout of the shared-bit device entry

The packing functions build the A.7.2.9 application proof bytes and the
five unhashed logical binding-tail fields. Group point encoding and its
readback are the concrete codec interface. The digest substitution from an
unhashed logical key to the shared primitive remains a separate experiment.
-/

namespace DeviceBinding.SharedBitWirePrivacy

open SharedBitLocalPrivacy SharedBitFSPrivacy
open OracleComp OracleSpec ENNReal MeasureTheory

set_option exponentiation.threshold 1024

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

/-- The device producer uses the device summand of the four-entry cache key. -/
def mixedEncoder (codec : PointEncoding G1 Tom) : Encoder G1 Tom CanonicalFourSlot.Key where
  address f := .inr ((logicalEncoder codec).address f)
  point key := match key with | .inl _ => none | .inr key => (logicalEncoder codec).point key
  marker key := match key with | .inl _ => none | .inr key => (logicalEncoder codec).marker key
  pointReads := (logicalEncoder codec).pointReads
  markerReads := (logicalEncoder codec).markerReads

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

/-- Widths checked at the concrete point codec boundary. -/
structure PointEncoding.CanonicalWidths (codec : PointEncoding G1 Tom) : Prop where
  p256 : ∀ K, (codec.p256 K).size = 33
  g1 : ∀ K, (codec.g1 K).size = 48
  tom : ∀ T, (codec.tom T).size = 33

@[simp] theorem i2osp_size (width n : Nat) : (i2osp width n).size = width := by
  simp [i2osp, ByteArray.size]

private theorem concatBytes_size {width : Nat} (xs : List ByteArray)
    (h : ∀ f ∈ xs, f.size = width) : (concatBytes xs).size = xs.length * width := by
  induction xs with
  | nil => simp [concatBytes]
  | cons f tail ih =>
    unfold concatBytes
    rw [List.foldr_cons, ByteArray.size_append, h f (by simp)]
    change width + (concatBytes tail).size = _
    rw [ih (fun g hg => h g (List.mem_cons_of_mem _ hg)), List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem packedTom_size (codec : PointEncoding G1 Tom) (h : codec.CanonicalWidths) (points : List Tom) :
    (packedTom codec points).size = points.length * 33 := by
  unfold packedTom
  rw [concatBytes_size (width := 33), List.length_map]
  intro x hx
  obtain ⟨T, _, rfl⟩ := List.mem_map.mp hx
  exact h.tom T

private theorem packedScalars_size (scalars : List TomScalar) : (packedScalars scalars).size = scalars.length * 32 := by
  unfold packedScalars
  rw [concatBytes_size (width := 32), List.length_map]
  intro bytes hb
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
  exact i2osp_size _ _

/-- At canonical widths each entered binding address carries the A.7.2.8
field sizes, including the first messages of every rejected set. -/
theorem tailBytes_sizes (codec : PointEncoding G1 Tom) (h : codec.CanonicalWidths) (frame : Frame G1 Tom) :
    let tail := tailBytes codec frame
    tail.noncePoint.size = 33 ∧ tail.transfers.size = frame.transfers.length * 81 ∧
      tail.onCurve.size = 297 ∧ tail.link.size = 396 ∧ tail.scalarMultiplication.size = frame.rounds.length * 462 := by
  simp only [tailBytes, h.p256, packOnCurve, packLink, packedTom_size _ h, paFirsts, List.length_append,
    List.length_ofFn, List.length_cons, List.length_nil]
  refine ⟨True.intro, ?_, True.intro, True.intro, ?_⟩
  · rw [concatBytes_size (width := 81), List.length_map]
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    simp only [packTransferFirst, ByteArray.size_append, h.g1, h.tom]
  · rw [concatBytes_size (width := 462), List.length_map]
    intro x hx
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    simp only [packRound, packedTom_size _ h, paFirsts, List.length_append, List.length_cons, List.length_nil]

private theorem packTransfer_size (codec : PointEncoding G1 Tom) (h : codec.CanonicalWidths) (width : Nat)
    (entry : G1 × Tom) (reply : TransferPayload) : (packTransfer codec width entry reply).size = 145 + width := by
  simp only [packTransfer, packTransferFirst, ByteArray.size_append, i2osp_size, h.g1, h.tom]
  omega

private theorem packRoundResponse_size (codec : PointEncoding G1 Tom) (h : codec.CanonicalWidths)
    (first : SMFirst Tom) (reply : SMResponse TomScalar) : (packRoundResponse codec first reply).size = 942 := by
  simp only [packRoundResponse, packRound, ByteArray.size_append, i2osp_size, packedTom_size _ h,
    packedScalars_size, paResponses, paFirsts, List.length_append, List.length_cons, List.length_nil]

/-- The packer realizes the exact A.7.2.9 byte count, parameterized by the
number of limbs and the registered transfer configuration. -/
theorem encodeProof_size (codec : PointEncoding G1 Tom) (h : codec.CanonicalWidths) (cfg : TransferConfig)
    {limbs : Nat} (salt : DeviceSignatureSalt) (first : DeviceAnnouncements G1 Tom limbs cfg.reps)
    (reply : DeviceResponses limbs cfg.reps) :
    (encodeProof codec cfg salt first reply).size =
      121980 + limbs * 33 + (limbs * cfg.reps) * (145 + (cfg.bx + cfg.bc + cfg.bf + 7) / 8) := by
  unfold encodeProof packPayload
  simp only [packOnCurve, packLink, ByteArray.size_append, i2osp_size, h.p256, packedTom_size _ h,
    packedScalars_size, paResponses, paFirsts, List.length_append, List.length_cons, List.length_nil,
    List.length_ofFn]
  rw [concatBytes_size (width := 145 + (cfg.bx + cfg.bc + cfg.bf + 7) / 8), concatBytes_size (width := 942)]
  · simp only [List.length_zipWith, List.length_ofFn, min_self]
    have hMagic : ("EPH".toUTF8.push 1).size = 4 := rfl
    rw [hMagic]
    omega
  · intro f hf
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    rw [List.getElem_zipWith]
    exact packRoundResponse_size codec h _ _
  · intro f hf
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
    rw [List.getElem_zipWith]
    exact packTransfer_size codec h _ _ _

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

/-- Run the honest device entry inside the four-entry native mixed cache. The
full answer stays in the cache while the responder uses its device words. -/
noncomputable def realMixed (codec : PointEncoding G1 Tom) (C : Context G1 Tom cfg) (w : Witness C)
    (cache : Socket.Cache CanonicalFourSlot.Key (MixedChallenge .sharedBit C.stmt.commitments.length cfg.reps cfg.bc)) :
    ProbComp (Output G1 Tom CanonicalFourSlot.Key cfg C.stmt.commitments.length
      (MixedChallenge .sharedBit C.stmt.commitments.length cfg.reps cfg.bc)) :=
  realProjected C (mixedEncoder codec) (fun answer => answer.2.2) w cache

/-- The mixed cache admits the same abort estimate at any state reached by the
preceding presentation slots. -/
theorem realMixed_abort_le (codec : PointEncoding G1 Tom) (C : Context G1 Tom cfg) (w : Witness C)
    (cache : Socket.Cache CanonicalFourSlot.Key (MixedChallenge .sharedBit C.stmt.commitments.length cfg.reps cfg.bc))
    (hm : ∀ j, w.m j < 2 ^ cfg.bx) (signerTail : ℝ≥0∞)
    (hRetry : ∀ rho : Fin C.stmt.commitments.length → TomScalar,
      retryFailure C w (tomValues C w rho) ^ C.cap ≤ signerTail) :
    Pr{let o ← realMixed codec C w cache}[SharedBitFSPrivacy.aborts o.view] ≤ signerTail +
      (((C.stmt.commitments.length * cfg.reps : Nat) : ℝ≥0∞) * transferMaskLoss cfg) ^ C.sets := by
  let project (answer : MixedChallenge .sharedBit C.stmt.commitments.length cfg.reps cfg.bc) := answer.2.2
  unfold realMixed
  exact realProjected_abort_le C (mixedEncoder codec) project w cache hm signerTail hRetry

/-- The other three slots can reuse every scalar entry in the shared cache. -/
theorem realMixed_preserves_scalar (codec : PointEncoding G1 Tom) (C : Context G1 Tom cfg) (w : Witness C)
    (cache : Socket.Cache CanonicalFourSlot.Key (MixedChallenge .sharedBit C.stmt.commitments.length cfg.reps cfg.bc))
    {out : Output G1 Tom CanonicalFourSlot.Key cfg C.stmt.commitments.length
      (MixedChallenge .sharedBit C.stmt.commitments.length cfg.reps cfg.bc)}
    (ho : out ∈ support (realMixed codec C w cache)) (key : ByteArray × ByteArray) :
    out.cache (.inl key) = cache (.inl key) :=
  realProjected_preserves C (mixedEncoder codec) (fun answer => answer.2.2) w cache ho (.inl key)
    (fun _ => Sum.inl_ne_inr)

/-- Successful honest bytes carry exactly the parsed transcript for the
whole mixed tuple retained at the successful binding key. -/
theorem realMixed_success_bytes (codec : PointEncoding G1 Tom) (C : Context G1 Tom cfg)
    (w : Witness C) (adm : Admitted C w)
    (cache : Socket.Cache CanonicalFourSlot.Key (MixedChallenge .sharedBit C.stmt.commitments.length cfg.reps cfg.bc))
    (hGT : C.GT ≠ 0) (hBits : cfg.bx = C.stmt.limbBits)
    (hAllowed : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (hCfg : cfg.Valid)
    (hCount : C.stmt.commitments.length = 2 * ((256 + cfg.bx - 1) / cfg.bx))
    {out : Output G1 Tom CanonicalFourSlot.Key cfg C.stmt.commitments.length
      (MixedChallenge .sharedBit C.stmt.commitments.length cfg.reps cfg.bc)}
    (ho : out ∈ support (realMixed codec C w cache))
    {T : Fin C.stmt.commitments.length → Tom} {salt : DeviceSignatureSalt} {K : P256Point}
    {tr : TransferSelectionView G1 Tom} {body : BodyView Tom} {transfers : List TransferPayload}
    (hview : out.view = (T, some (salt, K, tr, body))) (hselected : tr.selected = some transfers) :
    ∃ (reply : MixedChallenge .sharedBit C.stmt.commitments.length cfg.reps cfg.bc)
      (ok : AcceptedView C T salt K tr transfers body reply.2.2),
      encodeView codec cfg out.view = some (encodeProof codec cfg salt ok.first ok.response) ∧
      out.entered.getLast? = some (.inr (proofAddress C (logicalEncoder codec) salt ok.first), reply) ∧
      out.cache (.inr (proofAddress C (logicalEncoder codec) salt ok.first)) = some reply := by
  obtain ⟨reply, ok, hTrace, hCache⟩ := realProjected_success_verifies C (mixedEncoder codec) (fun answer => answer.2.2)
    w adm cache hGT hBits hAllowed hCfg hCount ho hview hselected
  refine ⟨reply, ok, ?_, hTrace, hCache⟩
  rw [hview]
  exact encodeView_eq_proof codec C hselected ok

/-- The canonical wrapper's typed equations after reading the emitted statement,
first message and response. The whole mixed tuple supplies the verifier's word. -/
theorem nativeChecks_of_acceptedView (C : Context G1 Tom cfg)
    {T : Fin C.stmt.commitments.length → Tom} {salt : DeviceSignatureSalt} {K : P256Point}
    {tr : TransferSelectionView G1 Tom} {body : BodyView Tom} {transfers : List TransferPayload}
    (reply : MixedChallenge .sharedBit C.stmt.commitments.length cfg.reps cfg.bc)
    (ok : AcceptedView C T salt K tr transfers body reply.2.2)
    (s : DeviceSlotStatement G1 C.stmt.commitments.length) (hStatement : s.val = statementAt C T salt) :
    nativeDeviceChecks p256_order_annihilates (deviceSignatureRepresentative ∘ C.digest) ⟨C.Y0, C.Y1⟩
      C.GT C.HT s (⟨ok.first, ok.response⟩, reply.2) := by
  have hs : s = ⟨statementAt C T salt, rfl⟩ := Subtype.ext hStatement
  rw [hs]
  exact ok.verifies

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

/-- The ideal logical root and derivation interfaces for one fixed device profile. -/
abbrev LogicalSeparateSpec (limbs reps : Nat) :=
  Socket.TwoSpec LogicalDeviceKey BindingDigest (DeviceDerivationAddress limbs reps) FieldWord

/-- The canonical proof-byte comparison holds across adaptive logical root
and derivation queries on both sides of one presentation. A failed view
appears at this boundary as `none`, with its oracle effects retained. -/
theorem proofBytes_separate_tv {Setup Observed : Type} [MeasurableSpace Observed] [DiscreteMeasurableSpace Observed]
    (codec : PointEncoding G1 Tom) (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384)
    (w : Witness C) (adm : Admitted C w) (hHT : C.HT ≠ 0) (hEntries : 0 < C.stmt.commitments.length * cfg.reps)
    (before : OracleComp (LogicalSeparateSpec C.stmt.commitments.length cfg.reps) Setup) (qHP qGP : Nat)
    (hpRoot : IsQueryBoundP before (· matches .inl (.inr _)) qHP)
    (hpDeriv : IsQueryBoundP before (· matches .inr _) qGP)
    (observe : Setup → Option ByteArray → OracleComp (LogicalSeparateSpec C.stmt.commitments.length cfg.reps) Observed)
    (qH qG : Nat) (hRoot : ∀ a o, IsQueryBoundP (observe a o) (· matches .inl (.inr _)) qH)
    (hDeriv : ∀ a o, IsQueryBoundP (observe a o) (· matches .inr _) qG) :
    let roots := qHP + (C.sets + qH)
    let derivations := qGP + (C.sets * (C.stmt.commitments.length * cfg.reps) + 3 + qG)
    let next (a : Setup) (o : PublicOutput G1 Tom LogicalDeviceKey C.stmt.commitments.length) :=
      observe a (encodeView codec cfg o.1)
    measureETVDist (separateRealWithPrequeries C hb (logicalEncoder codec) w before next)
      (separateSimWithPrequeries C hb (logicalEncoder codec) before next) ≤
      ((roots * (roots + derivations) : Nat) : ℝ≥0∞) / Fintype.card BindingDigest +
        (rootLoss C qHP + (C.cap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) +
          128 * (2 / ((p256Order - 1 : Nat) : ℝ≥0∞)))) := by
  refine separate_prequeries_real_sim_tv C hb (logicalEncoder codec) w adm hHT hEntries before qHP qGP ?_ ?_
    (fun a out => observe a (encodeView codec cfg out.1)) qH qG ?_ ?_
  · convert hpRoot using 1
    funext pt
    rcases pt with (n | a) | i <;> rfl
  · convert hpDeriv using 1
    funext pt
    rcases pt with (n | a) | i <;> rfl
  · intro a out
    convert hRoot a (encodeView codec cfg out.1) using 1
    funext pt
    rcases pt with (n | key) | i <;> rfl
  · intro a out
    convert hDeriv a (encodeView codec cfg out.1) using 1
    funext pt
    rcases pt with (n | key) | i <;> rfl

end DeviceBinding.SharedBitWirePrivacy
