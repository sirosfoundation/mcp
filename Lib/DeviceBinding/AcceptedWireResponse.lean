-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AcceptedDigestAuthentication

/-! # The A.7.2.9 device proof response reader

The transfer and scalar-multiplication first messages are interleaved with
their responses in an EPH proof. The binding digest uses only the first
messages. The verifier obtains its responses from the same raw proof, including
the unreduced transfer integer and each separately range-checked scalar.
-/
namespace DeviceBinding.AcceptedTranscript

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

/-- Split heterogeneous fixed-width fields, consuming the complete input. -/
def wireBlocks : List Nat → Octets → Option (List Octets)
  | [], input => if input.isEmpty then some [] else none
  | width :: widths, input => do
    if width > input.length then none else
    let rest ← wireBlocks widths (input.drop width)
    pure (input.take width :: rest)

/-- Every returned octet belongs to exactly one field, in its original order. -/
theorem wireBlocks_exact {widths : List Nat} {raw : Octets} {fields : List Octets}
    (h : wireBlocks widths raw = some fields) : fields.map List.length = widths ∧ fields.flatten = raw := by
  induction widths generalizing raw fields with
  | nil =>
    cases raw <;> simp [wireBlocks] at h
    cases h
    simp
  | cons w ws ih =>
    simp only [wireBlocks] at h
    split at h
    · cases h
    · rename_i hsize
      obtain ⟨rest, hr, hp⟩ := Option.bind_eq_some_iff.mp h
      cases hp
      obtain ⟨len, concat⟩ := ih hr
      simp [len, concat, List.length_take, Nat.min_eq_left (Nat.le_of_not_gt hsize)]

/-- Concatenated fields split back into the original fields at their declared widths. -/
theorem wireBlocks_frame (fields : List Octets) :
    wireBlocks (fields.map List.length) fields.flatten = some fields := by
  induction fields with
  | nil => rfl
  | cons field fields ih => simp [wireBlocks, ih]

def checkedTom (word : Octets) : Option TomScalar :=
  if word.length = 32 ∧ unsigned word < tomOrder then some (unsigned word : TomScalar) else none

/-- Field elements are admitted only when their original big-endian integers
are canonical. This also characterizes the mathematical value after parsing. -/
theorem checkedTom_exact {word : Octets} {s : TomScalar} (h : checkedTom word = some s) :
    word.length = 32 ∧ unsigned word < tomOrder ∧ s.val = unsigned word := by
  unfold checkedTom at h
  split at h
  next hw =>
    cases h
    exact ⟨hw.1, hw.2, ZMod.val_natCast_of_lt hw.2⟩
  next => cases h

def paOfFields (w : Fin 12 → TomScalar) : PAResponse TomScalar :=
  ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10, w 11⟩

def wireTransfer (zWidth : Nat) (word : Octets) : Option (Octets × TransferPayload) := do
  let [first, z, s1, s2] ← wireBlocks [81, zWidth, 32, 32] word | none
  if unsigned s1 ≥ blsOrder then none else
  let t ← checkedTom s2
  pure (first, ⟨unsigned z, (unsigned s1 : BLSScalar), t⟩)

/-- The transfer's `z` is the integer in the proof. Only the two response
scalars are interpreted in their respective groups. -/
theorem wireTransfer_exact {zWidth : Nat} {word first : Octets} {p : TransferPayload}
    (h : wireTransfer zWidth word = some (first,p)) :
    ∃ z s1 s2, wireBlocks [81,zWidth,32,32] word = some [first,z,s1,s2] ∧
      p.z = unsigned z ∧ p.s1.val = unsigned s1 ∧ p.s2.val = unsigned s2 := by
  unfold wireTransfer at h
  obtain ⟨parts, hparts, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  next a z x y =>
    split at h
    · cases h
    · rename_i hbls
      obtain ⟨t, ht, hp⟩ := Option.bind_eq_some_iff.mp h
      cases hp
      exact ⟨z,x,y,hparts,rfl,ZMod.val_natCast_of_lt (Nat.lt_of_not_ge hbls),(checkedTom_exact ht).2.2⟩
  next => cases h

def wireRound (word : Octets) : Option (Octets × SMResponse TomScalar) := do
  let [first, a, r, pa] ← wireBlocks [462,32,64,384] word | none
  if unsigned a ≥ p256Order then none else
  let blind ← readVector checkedTom 32 2 r
  let z ← readVector checkedTom 32 12 pa
  pure (first, ⟨unsigned a, (blind 0, blind 1), paOfFields z⟩)

theorem wireRound_exact {word first : Octets} {res : SMResponse TomScalar}
    (h : wireRound word = some (first,res)) :
    ∃ (a r pa : Octets) (blind : Fin 2 → TomScalar) (z : Fin 12 → TomScalar),
      wireBlocks [462,32,64,384] word = some [first,a,r,pa] ∧ res.alpha = unsigned a ∧
      res.alpha < p256Order ∧ readVector checkedTom 32 2 r = some blind ∧
      readVector checkedTom 32 12 pa = some z ∧ res.blindings = (blind 0, blind 1) ∧ res.pa = paOfFields z := by
  unfold wireRound at h
  obtain ⟨parts, hparts, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  next f a r pa =>
    split at h
    · cases h
    · rename_i halpha
      obtain ⟨blind, hb, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨z, hz, hp⟩ := Option.bind_eq_some_iff.mp h
      cases hp
      exact ⟨a,r,pa,blind,z,hparts,rfl,Nat.lt_of_not_ge halpha,hb,hz,rfl,rfl⟩
  next => cases h

private def paFields (r : PAResponse TomScalar) : Fin 12 → TomScalar :=
  ![r.t, r.rt, r.f, r.rf, r.e1, r.e2, r.g, r.rg, r.e3, r.v1, r.v2, r.v3]

private theorem paOfFields_paFields (r : PAResponse TomScalar) : paOfFields (paFields r) = r := by
  cases r
  rfl

private theorem checkedTom_frame (s : TomScalar) : checkedTom (frameUint 32 s.val) = some s := by
  have hVal := ZMod.val_lt s
  rw [checkedTom, unsigned_frameUint _ _ (lt_trans hVal (by decide : tomOrder < 256 ^ 32))]
  simp only [frameUint_length, true_and, hVal, ite_true, ZMod.natCast_zmod_val]

private def frameTomWords {n : Nat} (v : Fin n → TomScalar) : Octets :=
  (List.ofFn v).flatMap (fun x => frameUint 32 x.val)

private theorem frameTomWords_length {n : Nat} (v : Fin n → TomScalar) :
    (frameTomWords v).length = 32 * n := by
  unfold frameTomWords
  rw [flatMap_fixedLength (fun x : TomScalar => frameUint 32 x.val)
    (fun x => frameUint_length 32 x.val), List.length_ofFn, Nat.mul_comm]

private theorem readTomWords_frame {n : Nat} (v : Fin n → TomScalar) :
    readVector checkedTom 32 n (frameTomWords v) = some v :=
  @readVector_frame TomScalar checkedTom 32 n (fun x => frameUint 32 x.val) v (fun _ => frameUint_length _ _)
    (fun i => checkedTom_frame (v i))

private def frameTransfer (zWidth : Nat) (r : Octets × TransferPayload) : Octets :=
  [r.1, frameUint zWidth r.2.z, frameUint 32 r.2.s1.val, frameUint 32 r.2.s2.val].flatten

private theorem frameTransfer_length {zWidth : Nat} (r : Octets × TransferPayload)
    (hFirst : r.1.length = 81) : (frameTransfer zWidth r).length = 145 + zWidth := by
  simp [frameTransfer, hFirst, frameUint_length]
  omega

private theorem wireTransfer_from_blocks {zWidth : Nat} {raw first z s1 s2 : Octets}
    (hBlocks : wireBlocks [81,zWidth,32,32] raw = some [first,z,s1,s2])
    (hBls : unsigned s1 < blsOrder) {s : TomScalar} (hTom : checkedTom s2 = some s) :
    wireTransfer zWidth raw = some (first, ⟨unsigned z, (unsigned s1 : BLSScalar), s⟩) := by
  unfold wireTransfer
  rw [hBlocks]
  change (if unsigned s1 ≥ blsOrder then none else
    checkedTom s2 >>= fun t => some (first, (⟨unsigned z, (unsigned s1 : BLSScalar), t⟩ : TransferPayload))) = _
  rw [ite_eq_right (Nat.not_le.mpr hBls), hTom]
  rfl

private theorem wireTransfer_frame {zWidth : Nat} (r : Octets × TransferPayload)
    (hFirst : r.1.length = 81) (hZ : r.2.z < 256 ^ zWidth) :
    wireTransfer zWidth (frameTransfer zWidth r) = some r := by
  rcases r with ⟨first,z,s1,s2⟩
  let parts := [first, frameUint zWidth z, frameUint 32 s1.val, frameUint 32 s2.val]
  have hWidths : parts.map List.length = [81,zWidth,32,32] := by
    simp only [parts, List.map_cons, List.map_nil, hFirst, frameUint_length]
  have hBlocks : wireBlocks [81,zWidth,32,32] parts.flatten = some parts :=
    hWidths ▸ wireBlocks_frame parts
  have hS1 := ZMod.val_lt s1
  have hWord : unsigned (frameUint 32 s1.val) = s1.val :=
    unsigned_frameUint _ _ (hS1.trans (by decide : blsOrder < 256 ^ 32))
  have hZWord : unsigned (frameUint zWidth z) = z := unsigned_frameUint _ _ hZ
  have hBls : unsigned (frameUint 32 s1.val) < blsOrder := hWord.symm ▸ hS1
  have hRead := wireTransfer_from_blocks hBlocks hBls (checkedTom_frame s2)
  change wireTransfer zWidth parts.flatten = _
  rw [hRead, hZWord, hWord, ZMod.natCast_zmod_val]

private def blindFields (r : SMResponse TomScalar) : Fin 2 → TomScalar :=
  ![r.blindings.1, r.blindings.2]

private def frameRound (r : Octets × SMResponse TomScalar) : Octets :=
  [r.1, frameUint 32 r.2.alpha, frameTomWords (blindFields r.2), frameTomWords (paFields r.2.pa)].flatten

private theorem frameRound_length (r : Octets × SMResponse TomScalar) (hFirst : r.1.length = 462) :
    (frameRound r).length = 942 := by
  simp [frameRound, hFirst, frameUint_length, frameTomWords_length]

private theorem wireRound_from_blocks {raw first a r pa : Octets}
    (hBlocks : wireBlocks [462,32,64,384] raw = some [first,a,r,pa])
    (hAlpha : unsigned a < p256Order)
    {blind : Fin 2 → TomScalar} {z : Fin 12 → TomScalar}
    (hBlind : readVector checkedTom 32 2 r = some blind) (hPA : readVector checkedTom 32 12 pa = some z) :
    wireRound raw = some (first, ⟨unsigned a, (blind 0, blind 1), paOfFields z⟩) := by
  unfold wireRound
  rw [hBlocks]
  change (if unsigned a ≥ p256Order then none else do
    let blind ← readVector checkedTom 32 2 r
    let z ← readVector checkedTom 32 12 pa
    some (first, (⟨unsigned a, (blind 0, blind 1), paOfFields z⟩ : SMResponse TomScalar))) = _
  rw [ite_eq_right (Nat.not_le.mpr hAlpha)]
  simp only [Option.bind_eq_bind, hBlind, hPA, Option.bind_some]

private theorem wireRound_frame (r : Octets × SMResponse TomScalar)
    (hFirst : r.1.length = 462) (hAlpha : r.2.alpha < p256Order) :
    wireRound (frameRound r) = some r := by
  rcases r with ⟨first,res⟩
  let parts := [first, frameUint 32 res.alpha, frameTomWords (blindFields res), frameTomWords (paFields res.pa)]
  have hWidths : parts.map List.length = [462,32,64,384] := by
    simp only [parts, List.map_cons, List.map_nil, hFirst, frameUint_length, frameTomWords_length]
  have hBlocks : wireBlocks [462,32,64,384] parts.flatten = some parts :=
    hWidths ▸ wireBlocks_frame parts
  have hAlphaWord : unsigned (frameUint 32 res.alpha) = res.alpha :=
    unsigned_frameUint _ _ (hAlpha.trans (by decide : p256Order < 256 ^ 32))
  have hAlphaBound : unsigned (frameUint 32 res.alpha) < p256Order := hAlphaWord.symm ▸ hAlpha
  have hRead := wireRound_from_blocks hBlocks hAlphaBound (readTomWords_frame (blindFields res))
    (readTomWords_frame (paFields res.pa))
  change wireRound parts.flatten = _
  rw [hRead, hAlphaWord, paOfFields_paFields]
  cases res
  rfl

structure WireEPH (limbs reps : Nat) where
  holderNonce : Octets
  tomCommitments : Octets
  tail : DeviceBindingTailBytes
  responses : DeviceResponses limbs reps

def wireWidths (limbs : Nat) (cfg : TransferConfig) : List Nat :=
  [4,32,33,33 * limbs,(145 + (cfg.bx + cfg.bc + cfg.bf + 7) / 8) * (limbs * cfg.reps),
    297,256,396,384,2,942 * 128]

def firstBytes {n : Nat} {p : Type} (v : Fin n → Octets × p) : ByteArray :=
  bytes (List.ofFn fun i => (v i).1).flatten

/-- Consume magic, salt, nonce point, T, transfers, on-curve, link and SM
rounds. Every byte must be consumed. Actual group decoding follows in the
retained logical-key reader. -/
def readEPH (limbs : Nat) (cfg : TransferConfig) (input : ByteArray) : Option (WireEPH limbs cfg.reps) := do
  let [magic, nh, k, t, tr, oc, ocZ, link, linkZ, count, rounds] ← wireBlocks (wireWidths limbs cfg) (octets input) | none
  if magic ≠ [69, 80, 72, 1] ∨ count ≠ [0, 128] then none else
  let zWidth := (cfg.bx + cfg.bc + cfg.bf + 7) / 8
  let trv ← readVector (wireTransfer zWidth) (145 + zWidth) (limbs * cfg.reps) tr
  let curve ← readVector checkedTom 32 8 ocZ
  let pa ← readVector checkedTom 32 12 linkZ
  let sm ← readVector wireRound 942 128 rounds
  pure ⟨nh, t, ⟨bytes k, firstBytes trv, bytes oc, bytes link, firstBytes sm⟩,
    ⟨fun j i => (trv (finProdFinEquiv (j,i))).2, curve, paOfFields pa, fun r => (sm r).2⟩⟩

/-- Parsed A.7.2 announcements and responses in their original wire order. -/
structure EPHProofFrame (limbs reps : Nat) where
  holderNonce : Octets
  noncePoint : Octets
  tomCommitments : Octets
  transferFirst : Fin (limbs * reps) → Octets
  onCurveFirst : Octets
  linkFirst : Octets
  roundFirst : SMRound → Octets
  responses : DeviceResponses limbs reps

namespace EPHProofFrame

private def transferRows {limbs reps : Nat} (p : EPHProofFrame limbs reps) :
    Fin (limbs * reps) → Octets × TransferPayload :=
  fun i =>
    let pair := (finProdFinEquiv (m := limbs) (n := reps)).symm i
    (p.transferFirst i, p.responses.transfer pair.1 pair.2)

private def roundRows {limbs reps : Nat} (p : EPHProofFrame limbs reps) :
    SMRound → Octets × SMResponse TomScalar :=
  fun i => (p.roundFirst i, p.responses.sm i)

/-- The five digest fields are exactly the first messages in the proof. -/
def wire {limbs reps : Nat} (p : EPHProofFrame limbs reps) : WireEPH limbs reps :=
  ⟨p.holderNonce, p.tomCommitments,
    ⟨bytes p.noncePoint, firstBytes p.transferRows, bytes p.onCurveFirst, bytes p.linkFirst,
      firstBytes p.roundRows⟩, p.responses⟩

private def sections {limbs reps : Nat} (p : EPHProofFrame limbs reps) (zWidth : Nat) : List Octets :=
  [[69,80,72,1],p.holderNonce,p.noncePoint,p.tomCommitments,
    (List.ofFn p.transferRows).flatMap (frameTransfer zWidth),
    p.onCurveFirst,frameTomWords p.responses.onCurve,p.linkFirst,
    frameTomWords (paFields p.responses.link),[0,128],
    (List.ofFn p.roundRows).flatMap frameRound]

/-- Reassemble the original wire proof from its parsed fields. -/
def encode {limbs : Nat} (cfg : TransferConfig) (p : EPHProofFrame limbs cfg.reps) : ByteArray :=
  bytes (p.sections ((cfg.bx + cfg.bc + cfg.bf + 7) / 8)).flatten

/-- Fixed first-message spans and the ranges of the two unreduced integers.
    The BLS and Tom scalar words are canonical by their types. -/
structure Fits {limbs : Nat} (cfg : TransferConfig) (p : EPHProofFrame limbs cfg.reps) : Prop where
  holderNonce : p.holderNonce.length = 32
  noncePoint : p.noncePoint.length = 33
  tomCommitments : p.tomCommitments.length = 33 * limbs
  transferFirst : ∀ i, (p.transferFirst i).length = 81
  transferZ : ∀ j i, (p.responses.transfer j i).z < 256 ^ ((cfg.bx + cfg.bc + cfg.bf + 7) / 8)
  onCurveFirst : p.onCurveFirst.length = 297
  linkFirst : p.linkFirst.length = 396
  roundFirst : ∀ i, (p.roundFirst i).length = 462
  roundAlpha : ∀ i, (p.responses.sm i).alpha < p256Order

end EPHProofFrame

private theorem fixedRows_length {A : Type} {n w : Nat} (rows : Fin n → A) (encode : A → Octets)
    (h : ∀ i, (encode (rows i)).length = w) :
    ((List.ofFn rows).flatMap encode).length = w * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.flatMap_cons, List.length_append, h 0, ih _ (fun i => h i.succ),
      Nat.mul_succ, Nat.add_comm]

private theorem EPHProofFrame.section_widths {limbs : Nat} {cfg : TransferConfig}
    (p : EPHProofFrame limbs cfg.reps) (h : p.Fits cfg) :
    (p.sections ((cfg.bx + cfg.bc + cfg.bf + 7) / 8)).map List.length = wireWidths limbs cfg := by
  let zw := (cfg.bx + cfg.bc + cfg.bf + 7) / 8
  let tr := (List.ofFn p.transferRows).flatMap (frameTransfer zw)
  let rounds := (List.ofFn p.roundRows).flatMap frameRound
  have trLength (i : Fin (limbs * cfg.reps)) : (frameTransfer zw (p.transferRows i)).length = 145 + zw :=
    frameTransfer_length _ (h.transferFirst i)
  have roundLength (i : SMRound) : (frameRound (p.roundRows i)).length = 942 :=
    frameRound_length _ (h.roundFirst i)
  have hTransfer : tr.length = (145 + zw) * (limbs * cfg.reps) :=
    fixedRows_length _ _ trLength
  have hRounds : rounds.length = 942 * 128 :=
    fixedRows_length _ _ roundLength
  change ([4,p.holderNonce.length,p.noncePoint.length,p.tomCommitments.length,tr.length,
      p.onCurveFirst.length,(frameTomWords p.responses.onCurve).length,p.linkFirst.length,
      (frameTomWords (paFields p.responses.link)).length,2,rounds.length] : List Nat) = _
  rw [h.holderNonce, h.noncePoint, h.tomCommitments, hTransfer, h.onCurveFirst, h.linkFirst, hRounds,
      frameTomWords_length, frameTomWords_length]
  rfl

/-- The fitted EPH proof has the exact width dictated by the registered dimensions. -/
theorem EPHProofFrame.Fits.encode_length {limbs : Nat} {cfg : TransferConfig}
    {p : EPHProofFrame limbs cfg.reps} (h : p.Fits cfg) :
    (octets (p.encode cfg)).length = (wireWidths limbs cfg).sum := by
  change (octets (bytes (p.sections ((cfg.bx + cfg.bc + cfg.bf + 7) / 8)).flatten)).length = _
  rw [show ∀ x : Octets, octets (bytes x) = x from fun x => by simp [bytes, octets], List.length_flatten, p.section_widths h]

/-- The actual proof reader recovers the original nonce, all first messages,
    and each response from their canonical A.7.2 serialization. The supplied
    bytes may be the original verifier input via `hProof`. -/
theorem readEPH_frame {limbs : Nat} {cfg : TransferConfig} {proof : ByteArray}
    (p : EPHProofFrame limbs cfg.reps) (h : p.Fits cfg) (hProof : proof = p.encode cfg) :
    readEPH limbs cfg proof = some p.wire := by
  let zw := (cfg.bx + cfg.bc + cfg.bf + 7) / 8
  let tr := (List.ofFn p.transferRows).flatMap (frameTransfer zw)
  let rounds := (List.ofFn p.roundRows).flatMap frameRound
  have trLength (i : Fin (limbs * cfg.reps)) : (frameTransfer zw (p.transferRows i)).length = 145 + zw :=
    frameTransfer_length _ (h.transferFirst i)
  have roundLength (i : SMRound) : (frameRound (p.roundRows i)).length = 942 :=
    frameRound_length _ (h.roundFirst i)
  have hWidths : (p.sections zw).map List.length = wireWidths limbs cfg := p.section_widths h
  have hBlocks : wireBlocks (wireWidths limbs cfg) (octets proof) = some (p.sections zw) := by
    rw [← hWidths, hProof]
    change wireBlocks ((p.sections zw).map List.length) (octets (bytes (p.sections zw).flatten)) = _
    simpa only [bytes, octets, List.toList_toArray] using wireBlocks_frame (p.sections zw)
  have hTr : readVector (wireTransfer zw) (145 + zw) _ tr = some p.transferRows :=
    readVector_frame (frameTransfer zw) p.transferRows trLength (fun i =>
      wireTransfer_frame _ (h.transferFirst i) (h.transferZ _ _))
  have hSM : readVector wireRound 942 128 rounds = some p.roundRows :=
    readVector_frame frameRound p.roundRows roundLength (fun i =>
      wireRound_frame _ (h.roundFirst i) (h.roundAlpha i))
  have hOrder : (fun j i => (p.transferRows (finProdFinEquiv (j,i))).2) = p.responses.transfer := by
    funext j i
    simp [EPHProofFrame.transferRows]
  unfold readEPH
  rw [hBlocks]
  change (do
    if ([69,80,72,1] : Octets) ≠ [69,80,72,1] ∨ ([0,128] : Octets) ≠ [0,128] then none else
    let trv ← readVector (wireTransfer zw) (145 + zw) (limbs * cfg.reps) tr
    let curve ← readVector checkedTom 32 8 (frameTomWords p.responses.onCurve)
    let link ← readVector checkedTom 32 12 (frameTomWords (paFields p.responses.link))
    let sm ← readVector wireRound 942 128 rounds
    pure (⟨p.holderNonce, p.tomCommitments,
      ⟨bytes p.noncePoint, firstBytes trv, bytes p.onCurveFirst, bytes p.linkFirst, firstBytes sm⟩,
      ⟨fun j i => (trv (finProdFinEquiv (j,i))).2, curve, paOfFields link, fun i => (sm i).2⟩⟩ :
        WireEPH limbs cfg.reps)) = _
  simp only [ne_self_iff_false, or_self, ite_false, hTr, readTomWords_frame, hSM,
    Option.bind_eq_bind, Option.bind_some, paOfFields_paFields, hOrder]
  rfl

/-- The selected transfer, on-curve, link and SM responses are the exact
outputs of their individual readers on disjoint blocks of the original proof. -/
theorem readEPH_origin {limbs : Nat} {cfg : TransferConfig} {input : ByteArray} {e : WireEPH limbs cfg.reps}
    (h : readEPH limbs cfg input = some e) :
    let zw := (cfg.bx + cfg.bc + cfg.bf + 7) / 8
    ∃ (k tr oc ocZ lk lkZ rounds : Octets) (tv : Fin (limbs * cfg.reps) → Octets × TransferPayload)
      (curve : Fin 8 → TomScalar) (pa : Fin 12 → TomScalar) (sm : SMRound → Octets × SMResponse TomScalar),
      wireBlocks (wireWidths limbs cfg) (octets input) =
        some [[69,80,72,1],e.holderNonce,k,e.tomCommitments,tr,oc,ocZ,lk,lkZ,[0,128],rounds] ∧
      readVector (wireTransfer zw) (145 + zw) (limbs * cfg.reps) tr = some tv ∧
      readVector checkedTom 32 8 ocZ = some curve ∧ readVector checkedTom 32 12 lkZ = some pa ∧
      readVector wireRound 942 128 rounds = some sm ∧
      e.tail = ⟨bytes k, firstBytes tv, bytes oc, bytes lk, firstBytes sm⟩ ∧
      e.responses.transfer = (fun j i => (tv (finProdFinEquiv (j,i))).2) ∧
      e.responses.onCurve = curve ∧ e.responses.link = paOfFields pa ∧
      e.responses.sm = (fun i => (sm i).2) := by
  dsimp only
  unfold readEPH at h
  obtain ⟨parts, hparts, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  next magic nh k t tr oc ocZ lk lkZ count rounds =>
    split at h
    · cases h
    · rename_i htag
      obtain ⟨hm, hc⟩ := not_or.mp htag
      have hm' := not_ne_iff.mp hm
      have hc' := not_ne_iff.mp hc
      subst magic count
      obtain ⟨tv, ht, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨curve, hcurve, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨pa, hpa, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨sm, hsm, he⟩ := Option.bind_eq_some_iff.mp h
      cases he
      exact ⟨k,tr,oc,ocZ,lk,lkZ,rounds,tv,curve,pa,sm,hparts,ht,hcurve,hpa,hsm,rfl,rfl,rfl,rfl,rfl⟩
  next => cases h

/-- If each decoded element re-encodes to its own bytes, re-encoding the
    indexed vector recovers the complete original input. -/
theorem readVector_reencode {α : Type} (decode : Octets → Option α) (encode : α → Octets)
    (canonical : ∀ b x, decode b = some x → encode x = b) {n width : Nat}
    {raw : Octets} {rows : Fin n → α} (read : readVector decode width n raw = some rows) :
    (List.ofFn rows).flatMap encode = raw := by
  obtain ⟨parts, _, original, _, read⟩ := readVector_provenance read
  suffices ∀ xs : List Octets, ∀ ys : List α,
      xs.mapM decode = some ys → ys.flatMap encode = xs.flatten by
    exact (this parts (List.ofFn rows) read).trans original
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases h
    rfl
  | cons b rest ih =>
    intro ys h
    rw [List.mapM_cons] at h
    obtain ⟨x, hx, tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ys', hys', eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    simp only [List.flatMap_cons, List.flatten_cons, canonical _ _ hx, ih _ hys']

private theorem frameTomWords_of_read {n : Nat} {raw : Octets} {rows : Fin n → TomScalar}
    (read : readVector checkedTom 32 n raw = some rows) : frameTomWords rows = raw :=
  readVector_reencode checkedTom (fun s => frameUint 32 s.val) (fun _ _ h => by
    obtain ⟨width, _, value⟩ := checkedTom_exact h
    rw [value, ← width, frameUint_unsigned]) read

private theorem unsigned_width (word : Octets) : unsigned word < 256 ^ word.length := by
  induction word using List.reverseRecOn with
  | nil => decide
  | append_singleton init b ih =>
    have byte := UInt8.toNat_lt b
    simp only [List.length_append, List.length_singleton, pow_succ, unsigned,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    change 256 * unsigned init + b.toNat < 256 ^ init.length * 256
    omega

private theorem wireTransfer_reframed {zWidth : Nat} {raw first : Octets} {row : TransferPayload}
    (read : wireTransfer zWidth raw = some (first, row)) :
    first.length = 81 ∧ row.z < 256 ^ zWidth ∧ frameTransfer zWidth (first, row) = raw := by
  obtain ⟨z, s1, s2, blocks, hz, hs1, hs2⟩ := wireTransfer_exact read
  obtain ⟨widths, original⟩ := wireBlocks_exact blocks
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at widths
  obtain ⟨firstWidth, zWidthEq, s1Width, s2Width⟩ := widths
  refine ⟨firstWidth, by rw [hz, ← zWidthEq]; exact unsigned_width z, ?_⟩
  have encodeZ : frameUint zWidth row.z = z := by rw [hz, ← zWidthEq, frameUint_unsigned]
  have encodeBls : frameUint 32 row.s1.val = s1 := by rw [hs1, ← s1Width, frameUint_unsigned]
  have encodeTom : frameUint 32 row.s2.val = s2 := by rw [hs2, ← s2Width, frameUint_unsigned]
  simpa only [frameTransfer, encodeZ, encodeBls, encodeTom] using original

private theorem wireRound_reframed {raw first : Octets} {row : SMResponse TomScalar}
    (read : wireRound raw = some (first, row)) :
    first.length = 462 ∧ row.alpha < p256Order ∧ frameRound (first, row) = raw := by
  obtain ⟨a, r, pa, blind, words, blocks, alpha, bound, hBlind, hPA, rBlind, rPA⟩ := wireRound_exact read
  obtain ⟨widths, original⟩ := wireBlocks_exact blocks
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at widths
  obtain ⟨firstWidth, alphaWidth, _, _⟩ := widths
  have blindRows : blindFields row = blind := by
    unfold blindFields
    rw [rBlind]
    funext j
    fin_cases j <;> rfl
  have paRows : paFields row.pa = words := by
    rw [rPA]
    funext j
    fin_cases j <;> rfl
  refine ⟨firstWidth, bound, ?_⟩
  unfold frameRound
  rw [alpha, ← alphaWidth, frameUint_unsigned, blindRows, paRows, frameTomWords_of_read hBlind,
    frameTomWords_of_read hPA]
  exact original

private theorem decodedMem {α : Type} {decode : Octets → Option α} {parts : List Octets} {rows : List α}
    (read : parts.mapM decode = some rows) {row : α} (member : row ∈ rows) :
    ∃ word, decode word = some row := by
  induction parts generalizing rows with
  | nil =>
    cases read
    cases member
  | cons word rest ih =>
    rw [List.mapM_cons] at read
    obtain ⟨first, hFirst, restRead⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨tail, hTail, original⟩ := Option.bind_eq_some_iff.mp restRead
    cases original
    rcases List.mem_cons.mp member with same | inTail
    · subst first
      exact ⟨word, hFirst⟩
    · exact ih hTail inTail

private theorem readVector_has_row {α : Type} {decode : Octets → Option α} {width n : Nat}
    {raw : Octets} {rows : Fin n → α} (read : readVector decode width n raw = some rows) (i : Fin n) :
    ∃ word, decode word = some (rows i) := by
  obtain ⟨_, _, _, _, hParts⟩ := readVector_provenance read
  exact decodedMem hParts (List.mem_ofFn.mpr ⟨i, rfl⟩)

/-- A successful physical EPH read determines a bounded proof frame that
    serializes to the exact input and retains the actual verifier fields. -/
theorem readEPH_reframed {limbs : Nat} {cfg : TransferConfig} {raw : ByteArray} {actual : WireEPH limbs cfg.reps}
    (read : readEPH limbs cfg raw = some actual) :
    ∃ proof : EPHProofFrame limbs cfg.reps, proof.Fits cfg ∧ proof.encode cfg = raw ∧ proof.wire = actual := by
  let zWidth := (cfg.bx + cfg.bc + cfg.bf + 7) / 8
  obtain ⟨k, tr, oc, ocZ, lk, lkZ, rounds, tv, curve, pa, sm, blocks, hTr, hCurve, hPA, hSM,
    hTail, aTr, aCurve, aPA, aSM⟩ := readEPH_origin read
  let proof : EPHProofFrame limbs cfg.reps :=
    ⟨actual.holderNonce, k, actual.tomCommitments, fun i => (tv i).1, oc, lk, fun i => (sm i).1, actual.responses⟩
  have trRows : proof.transferRows = tv := by
    funext i
    change ((tv i).1, actual.responses.transfer (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) = tv i
    rw [aTr, ← finProdFinEquiv.apply_symm_apply i]
    simp
  have smRows : proof.roundRows = sm := by
    funext i
    change ((sm i).1, actual.responses.sm i) = sm i
    rw [aSM]
  obtain ⟨widths, original⟩ := wireBlocks_exact blocks
  simp only [wireWidths, List.map_cons, List.map_nil, List.cons.injEq, and_true] at widths
  obtain ⟨_, holder, nonce, tom, _, onCurve, _, link, _, _, _⟩ := widths
  have transferBounds (i : Fin (limbs * cfg.reps)) : (tv i).1.length = 81 ∧ (tv i).2.z < 256 ^ zWidth := by
    obtain ⟨word, row⟩ := readVector_has_row hTr i
    rcases rowEq : tv i with ⟨first, values⟩
    rw [rowEq] at row
    exact ⟨(wireTransfer_reframed row).1, (wireTransfer_reframed row).2.1⟩
  have roundBounds (i : SMRound) : (sm i).1.length = 462 ∧ (sm i).2.alpha < p256Order := by
    obtain ⟨word, row⟩ := readVector_has_row hSM i
    rcases rowEq : sm i with ⟨first, values⟩
    rw [rowEq] at row
    exact ⟨(wireRound_reframed row).1, (wireRound_reframed row).2.1⟩
  refine ⟨proof, ⟨holder, nonce, tom, fun i => (transferBounds i).1, ?_, onCurve, link,
    fun i => (roundBounds i).1, ?_⟩, ?_, ?_⟩
  · intro j i
    rw [show proof.responses.transfer j i = (tv (finProdFinEquiv (j,i))).2 from congrFun (congrFun aTr j) i]
    exact (transferBounds _).2
  · intro i
    rw [show proof.responses.sm i = (sm i).2 from congrFun aSM i]
    exact (roundBounds i).2
  · unfold EPHProofFrame.encode EPHProofFrame.sections
    change bytes [[69,80,72,1],actual.holderNonce,k,actual.tomCommitments,
      (List.ofFn proof.transferRows).flatMap (frameTransfer zWidth),
      oc,frameTomWords actual.responses.onCurve,lk,frameTomWords (paFields actual.responses.link),
      [0,128],(List.ofFn proof.roundRows).flatMap frameRound].flatten = raw
    have tr := readVector_reencode (wireTransfer zWidth) (frameTransfer zWidth)
      (fun _ x h => by obtain ⟨b, q⟩ := x; exact (wireTransfer_reframed h).2.2) hTr
    have round := readVector_reencode wireRound frameRound
      (fun _ x h => by obtain ⟨b, q⟩ := x; exact (wireRound_reframed h).2.2) hSM
    have paResponse : paFields actual.responses.link = pa := by
      rw [aPA]
      funext i
      fin_cases i <;> rfl
    rw [trRows, smRows, tr, round, aCurve, paResponse, frameTomWords_of_read hCurve,
      frameTomWords_of_read hPA, original, bytes_octets]
  · have actualTail : proof.wire.tail = actual.tail := by
      unfold EPHProofFrame.wire
      rw [trRows, smRows, hTail]
    change ({ actual with tail := proof.wire.tail } : WireEPH limbs cfg.reps) = actual
    rw [actualTail]

private theorem readFirstBytes {n w : Nat} {α : Type} (rows : Fin n → Octets × α)
    (width : ∀ i, (rows i).1.length = w) :
    readVector some w n (octets (firstBytes rows)) = some (fun i => (rows i).1) := by
  have flattened (xs : List Octets) : xs.flatMap id = xs.flatten := by
    induction xs with
    | nil => rfl
    | cons h t ih => simp only [List.flatMap_cons, id_eq, ih, List.flatten_cons]
  have read := readVector_frame id (fun i => (rows i).1) width (fun _ => rfl)
  rw [flattened] at read
  simpa only [firstBytes, bytes, octets, List.toList_toArray] using read

/-- On physical fixed-width frames the returned binding fields and
    responses determine the entire original proof frame. -/
theorem EPHProofFrame.eq_of_wire {limbs : Nat} {cfg : TransferConfig}
    {left right : EPHProofFrame limbs cfg.reps} (lFit : left.Fits cfg) (rFit : right.Fits cfg)
    (same : left.wire = right.wire) : left = right := by
  have holder := congrArg WireEPH.holderNonce same
  have tom := congrArg WireEPH.tomCommitments same
  have response := congrArg WireEPH.responses same
  have tail := congrArg WireEPH.tail same
  have nonce : left.noncePoint = right.noncePoint := by
    have := congrArg (fun t => octets t.noncePoint) tail
    simpa only [wire, bytes, octets, List.toList_toArray] using this
  have curve : left.onCurveFirst = right.onCurveFirst := by
    have := congrArg (fun t => octets t.onCurve) tail
    simpa only [wire, bytes, octets, List.toList_toArray] using this
  have link : left.linkFirst = right.linkFirst := by
    have := congrArg (fun t => octets t.link) tail
    simpa only [wire, bytes, octets, List.toList_toArray] using this
  have transfer : left.transferFirst = right.transferFirst := by
    have address := congrArg DeviceBindingTailBytes.transfers tail
    change firstBytes left.transferRows = firstBytes right.transferRows at address
    have l := readFirstBytes left.transferRows lFit.transferFirst
    rw [address] at l
    exact Option.some.inj (l.symm.trans (readFirstBytes right.transferRows rFit.transferFirst))
  have rounds : left.roundFirst = right.roundFirst := by
    have address := congrArg DeviceBindingTailBytes.scalarMultiplication tail
    change firstBytes left.roundRows = firstBytes right.roundRows at address
    have l := readFirstBytes left.roundRows lFit.roundFirst
    rw [address] at l
    exact Option.some.inj (l.symm.trans (readFirstBytes right.roundRows rFit.roundFirst))
  cases left; cases right
  simp only [EPHProofFrame.mk.injEq]
  exact ⟨holder, nonce, tom, transfer, curve, link, rounds, response⟩

/-- Matching the decoded fields of a physical read pins its exact accepted
    proof bytes. The two sides need only carry the same parsed wire data. -/
theorem readEPH_eq_encode_of_wire {limbs : Nat} {cfg : TransferConfig}
    {raw : ByteArray} {actual : WireEPH limbs cfg.reps} (read : readEPH limbs cfg raw = some actual)
    {expected : EPHProofFrame limbs cfg.reps} (fits : expected.Fits cfg) (same : expected.wire = actual) :
    raw = expected.encode cfg := by
  obtain ⟨proof, foundFits, original, found⟩ := readEPH_reframed read
  have sameProof := EPHProofFrame.eq_of_wire foundFits fits (found.trans same.symm)
  exact original.symm.trans (congrArg (EPHProofFrame.encode cfg) sameProof)

private def retainParsedEPH {G1 Tom : Type} {limbs coreCount L : Nat} (cfg : TransferConfig)
    (request : RegisteredRequest limbs coreCount L) (nonce : ByteArray)
    (g1 : ByteArray → Option G1) (tom : ByteArray → Option Tom)
    (message : ByteArray) (eph : WireEPH limbs cfg.reps) :
    let c := bindingCodec (reps := cfg.reps) request nonce g1 tom
    Option (c.Stmt × c.First × DeviceResponses limbs cfg.reps) := do
  let fields ← readMessageFields message
  if fields.nh ≠ eph.holderNonce ∨ fields.tom ≠ eph.tomCommitments then none else
    let retained ← retainLogicalKey (bindingCodec request nonce g1 tom) (message, eph.tail)
    pure (retained.1, retained.2, eph.responses)

/-- The presentation's response must describe the same nonce and original
Tom commitments as its signing preimage. This also binds its proof to the
entire five-field binding tail selected by the wire reader. -/
def retainEPH {G1 Tom : Type} {limbs coreCount L : Nat} (cfg : TransferConfig)
    (request : RegisteredRequest limbs coreCount L) (nonce : ByteArray)
    (g1 : ByteArray → Option G1) (tom : ByteArray → Option Tom) (message proof : ByteArray) :
    let c := bindingCodec (reps := cfg.reps) request nonce g1 tom
    Option (c.Stmt × c.First × DeviceResponses limbs cfg.reps) := do
  let eph ← readEPH limbs cfg proof
  retainParsedEPH cfg request nonce g1 tom message eph

theorem retainEPH_binding {G1 Tom : Type} {limbs coreCount L : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L} {nonce : ByteArray}
    {g1 : ByteArray → Option G1} {tom : ByteArray → Option Tom} {message proof : ByteArray}
    {s : (bindingCodec (reps := cfg.reps) request nonce g1 tom).Stmt}
    {first : (bindingCodec (reps := cfg.reps) request nonce g1 tom).First} {resp : DeviceResponses limbs cfg.reps}
    (h : retainEPH cfg request nonce g1 tom message proof = some (s, first, resp)) :
    ∃ eph fields, readEPH limbs cfg proof = some eph ∧ readMessageFields message = some fields ∧
      fields.nh = eph.holderNonce ∧ fields.tom = eph.tomCommitments ∧
      (bindingCodec request nonce g1 tom).hashIn s first = (message,eph.tail) ∧ resp = eph.responses := by
  obtain ⟨eph, heph, hs⟩ := Option.bind_eq_some_iff.mp h
  unfold retainParsedEPH at hs
  obtain ⟨fields, hf, hs⟩ := Option.bind_eq_some_iff.mp hs
  split at hs
  · cases hs
  · rename_i hlink
    obtain ⟨ret, hret, hp⟩ := Option.bind_eq_some_iff.mp hs
    cases hp
    obtain ⟨hn, ht⟩ := not_or.mp hlink
    exact ⟨eph,fields,heph,hf,not_ne_iff.mp hn,not_ne_iff.mp ht,retainLogicalKey_exact _ _ hret,rfl⟩

/-- The public request, the framed verifier environment and the EPH proof
    determine all fields of the device signing message. -/
def annexDeviceMessageFields {limbs coreCount L reps : Nat}
    (request : RegisteredRequest limbs coreCount L) (nonce : ByteArray)
    (outer : EnvelopeReadback) (eph : WireEPH limbs reps) : MessageFields :=
  ⟨octets "ecdsa-pop/1".toUTF8, request.pluginIndex, octets request.attributeName,
    octets request.params, frameEnvelope outer, eph.tomCommitments, octets nonce, eph.holderNonce⟩

/-- Construct the signing input from verifier data and the original EPH proof,
    then retain it through the same parser as `retainEPH`. -/
def retainAnnexEPH {G1 Tom : Type} {limbs coreCount L : Nat} (cfg : TransferConfig)
    (request : RegisteredRequest limbs coreCount L) (nonce : ByteArray)
    (g1 : ByteArray → Option G1) (tom : ByteArray → Option Tom)
    (outer : EnvelopeReadback) (proof : ByteArray) :
    let c := bindingCodec (reps := cfg.reps) request nonce g1 tom
    Option (c.Stmt × c.First × DeviceResponses limbs cfg.reps) := do
  let eph ← readEPH limbs cfg proof
  let message ← frameDeviceMessage (annexDeviceMessageFields request nonce outer eph)
  retainParsedEPH cfg request nonce g1 tom message eph

/-- Complete the EPH-only read from the original proof and signing preimage.
    Only the leaf reads of the statement and announcement points are supplied
    here. The proof reader, message framing, digest fields and responses are
    obtained from the declared A.7.2 fields. -/
theorem retainAnnexEPH_frame {G1 Tom : Type} {limbs coreCount L : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L} {nonce proof message : ByteArray}
    {g1 : ByteArray → Option G1} {tom : ByteArray → Option Tom} {outer : EnvelopeReadback}
    (p : EPHProofFrame limbs cfg.reps) (h : p.Fits cfg) (hProof : proof = p.encode cfg)
    (hMessage : frameDeviceMessage (annexDeviceMessageFields request nonce outer p.wire) = some message)
    (parsed : ParsedMessage G1 Tom request)
    (hParsed : readParsedMessage request g1 tom message = some parsed)
    (points : BindingTailPoints G1 Tom limbs cfg.reps)
    (hPoints : readBindingTailPoints readP256Compressed g1 tom p.wire.tail = some points) :
    ∃ (s : (bindingCodec (reps := cfg.reps) request nonce g1 tom).Stmt)
      (first : (bindingCodec (reps := cfg.reps) request nonce g1 tom).First),
      retainAnnexEPH cfg request nonce g1 tom outer proof = some (s, first, p.responses) ∧
      (bindingCodec request nonce g1 tom).hashIn s first = (message, p.wire.tail) ∧
      DeviceCanonicalCodecs.Stmt.decoded (bindingCodec request nonce g1 tom) s = parsed.deviceMessage ∧
      DeviceCanonicalCodecs.First.decoded (bindingCodec request nonce g1 tom) first = points.announcements := by
  let c := bindingCodec (reps := cfg.reps) request nonce g1 tom
  let fields := annexDeviceMessageFields request nonce outer p.wire
  have hFields : readMessageFields message = some fields := readMessageFields_frame hMessage
  have hSame : parsed.fields = fields :=
    Option.some.inj ((readParsedMessage_provenance hParsed).1.symm.trans hFields)
  have hS : c.decodeMessage message = some parsed.deviceMessage := by
    unfold DeviceCanonicalCodecs.decodeMessage
    change ((readParsedMessage request g1 tom message).map ParsedMessage.deviceMessage >>= fun m =>
      if m.pluginId = "ecdsa-pop/1".toUTF8 ∧ m.pluginIndex = c.request.pluginIndex ∧
        m.attributeName = c.request.attributeName ∧ m.params = c.request.params ∧
        m.nonce = c.request.nonce then some m else none) = _
    rw [hParsed]
    simp [ParsedMessage.deviceMessage, hSame, fields, annexDeviceMessageFields, c, bindingCodec, codec,
      RegisteredRequest.fixed, bytes_octets]
  have hF : c.readTail p.wire.tail = some points.announcements := by
    change (readBindingTailPoints readP256Compressed g1 tom p.wire.tail).map BindingTailPoints.announcements = _
    rw [hPoints]
    rfl
  have hKey : ∃ read, retainLogicalKey c (message, p.wire.tail) = some read := by
    unfold retainLogicalKey
    split
    next stmt first hs hf => exact ⟨_, rfl⟩
    next => simp_all
  obtain ⟨⟨s,first⟩, hRead⟩ := hKey
  have hExact := retainLogicalKey_exact c (message,p.wire.tail) hRead
  have hs : s.val = message := congrArg Prod.fst hExact
  have hf : first.val = p.wire.tail := congrArg Prod.snd hExact
  refine ⟨s, first, ?_, hExact, ?_, ?_⟩
  · unfold retainAnnexEPH
    rw [readEPH_frame p h hProof]
    change (frameDeviceMessage fields >>= fun m => retainParsedEPH cfg request nonce g1 tom m p.wire) = _
    rw [hMessage]
    change retainParsedEPH cfg request nonce g1 tom message p.wire = _
    unfold retainParsedEPH
    rw [hFields]
    have hMatches : ¬ (fields.nh ≠ p.wire.holderNonce ∨ fields.tom ≠ p.wire.tomCommitments) := by
      change ¬ (p.wire.holderNonce ≠ p.wire.holderNonce ∨ p.wire.tomCommitments ≠ p.wire.tomCommitments)
      simp
    have hRead' : retainLogicalKey (bindingCodec request nonce g1 tom) (message, p.wire.tail) =
        some (s, first) := hRead
    simp only [Option.bind_eq_bind, Option.bind_some, hMatches, ite_false, hRead']
    rfl
  · apply Option.some.inj
    rw [← c.stmt_decodes s, hs, hS]
  · apply Option.some.inj
    rw [← c.first_decodes first, hf, hF]

/-- A successful construction supplies the canonical-envelope equality for
    the retained-statement readback theorem, with the original proof. -/
theorem retainAnnexEPH_envelope {G1 Tom : Type} {limbs coreCount L : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L} {nonce : ByteArray}
    {g1 : ByteArray → Option G1} {tom : ByteArray → Option Tom}
    {outer : EnvelopeReadback} {proof : ByteArray}
    {s : (bindingCodec (reps := cfg.reps) request nonce g1 tom).Stmt}
    {first : (bindingCodec (reps := cfg.reps) request nonce g1 tom).First} {resp : DeviceResponses limbs cfg.reps}
    (h : retainAnnexEPH cfg request nonce g1 tom outer proof = some (s, first, resp)) :
    retainEPH cfg request nonce g1 tom s.val proof = some (s, first, resp) ∧
    octets (DeviceCanonicalCodecs.Stmt.decoded (bindingCodec request nonce g1 tom) s).env =
      frameEnvelope outer := by
  obtain ⟨eph, heph, hnext⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨message, hmessage, hret⟩ := Option.bind_eq_some_iff.mp hnext
  have hwire : retainEPH cfg request nonce g1 tom message proof = some (s, first, resp) := by
    simp [retainEPH, heph, hret]
  obtain ⟨_, _, _, _, _, _, haddress, _⟩ := retainEPH_binding hwire
  have hs : s.val = message := congrArg Prod.fst haddress
  have hfields := readMessageFields_frame hmessage
  obtain ⟨parsed, hp, hd⟩ := retainedStatement request nonce g1 tom
    (readBindingTail readP256Compressed g1 tom) s
  have hparsed := (readParsedMessage_provenance hp).1
  rw [hs, hfields] at hparsed
  have heq : (annexDeviceMessageFields request nonce outer eph).env = parsed.fields.env :=
    congrArg MessageFields.env (Option.some.inj hparsed)
  refine ⟨hs.symm ▸ hwire, ?_⟩
  change octets (DeviceCanonicalCodecs.Stmt.decoded
    (codec request nonce g1 tom (readBindingTail readP256Compressed g1 tom)) s).env =
      frameEnvelope outer
  rw [hd]
  simpa [ParsedMessage.deviceMessage, bytes, octets, annexDeviceMessageFields] using heq.symm

private theorem readParsedMessage_sameCredentialTom {G1 Tom : Type} {limbs coreCount L : Nat}
    {request : RegisteredRequest limbs coreCount L}
    {g1 : ByteArray → Option G1} {tom : ByteArray → Option Tom}
    {oldMessage nextMessage : ByteArray} {oldFields nextFields : MessageFields}
    {parsed : ParsedMessage G1 Tom request}
    (hOld : readMessageFields oldMessage = some oldFields) (hNext : readMessageFields nextMessage = some nextFields)
    (coreRead : readCredential request.credentialIndex oldFields.env = readCredential request.credentialIndex nextFields.env) (hTom : oldFields.tom = nextFields.tom)
    (read : readParsedMessage request g1 tom oldMessage = some parsed) :
    readParsedMessage request g1 tom nextMessage =
      some { parsed with fields := nextFields } := by
  obtain ⟨fields, hFields, hp⟩ := Option.bind_eq_some_iff.mp read
  have sameFields := Option.some.inj (hFields.symm.trans hOld)
  subst fields
  obtain ⟨core, hCore, hp⟩ := Option.bind_eq_some_iff.mp hp
  obtain ⟨points, hPoints, hp⟩ := Option.bind_eq_some_iff.mp hp
  have parsedEq : (⟨oldFields, core.val, core.property, points⟩ : ParsedMessage G1 Tom request) = parsed :=
    Option.some.inj hp
  subst parsed
  unfold readParsedMessage
  exact Option.bind_eq_some_iff.mpr ⟨nextFields, hNext, Option.bind_eq_some_iff.mpr
    ⟨core, (readCheckedCore_congr coreRead).symm.trans hCore, Option.bind_eq_some_iff.mpr ⟨points, hTom ▸ hPoints, rfl⟩⟩⟩

/-- Every successful EPH-only read can be reframed at an admitted replacement
    nonce, with the same proof, responses and selected environment bytes. -/
theorem retainAnnexEPH_rebindEnvelopeAndNonce {G1 Tom : Type} {limbs coreCount L : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L}
    {g1 : ByteArray → Option G1} {tom : ByteArray → Option Tom} {oldNonce proof : ByteArray} {outer : EnvelopeReadback}
    {s : (bindingCodec (reps := cfg.reps) request oldNonce g1 tom).Stmt}
    {first : (bindingCodec (reps := cfg.reps) request oldNonce g1 tom).First}
    {resp : DeviceResponses limbs cfg.reps}
    (read : retainAnnexEPH cfg request oldNonce g1 tom outer proof =
      some (s, first, resp)) (nonce : ByteArray) (w : (octets nonce).length < 256 ^ 4)
    (nextOuter : EnvelopeReadback) (width : (frameEnvelope nextOuter).length = (frameEnvelope outer).length)
    (cred : readCredential request.credentialIndex (frameEnvelope outer) =
      readCredential request.credentialIndex (frameEnvelope nextOuter)) :
    ∃ (next : (bindingCodec (reps := cfg.reps) request nonce g1 tom).Stmt)
      (nextFirst : (bindingCodec (reps := cfg.reps) request nonce g1 tom).First),
      retainAnnexEPH cfg request nonce g1 tom nextOuter proof =
        some (next, nextFirst, resp) ∧
      ∃ oldFields nextFields, readMessageFields s.val = some oldFields ∧
        readMessageFields next.val = some nextFields ∧ oldFields.env = frameEnvelope outer ∧ nextFields.env = frameEnvelope nextOuter := by
  obtain ⟨eph, hEph, rem⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨message, hFrame, kept⟩ := Option.bind_eq_some_iff.mp rem
  have hOriginal : retainEPH cfg request oldNonce g1 tom message proof =
      some (s, first, resp) :=
    Option.bind_eq_some_iff.mpr ⟨eph, hEph, kept⟩
  obtain ⟨wire, _, hWire, _, _, _, address, responses⟩ := retainEPH_binding hOriginal
  have sameWire := Option.some.inj (hWire.symm.trans hEph)
  subst wire
  have messageExact : s.val = message := congrArg Prod.fst address
  have firstExact : first.val = eph.tail := congrArg Prod.snd address
  obtain ⟨intermediate, hNonce⟩ := frameDeviceMessage_rebindNonce hFrame (octets nonce) w
  obtain ⟨nextMessage, hFrameNext⟩ := frameDeviceMessage_rebindEnvelope hNonce (frameEnvelope nextOuter) width
  let nextFields := annexDeviceMessageFields request nonce nextOuter eph
  have hNextFields : readMessageFields nextMessage = some nextFields := readMessageFields_frame hFrameNext
  have hOldFields : readMessageFields s.val = some (annexDeviceMessageFields request oldNonce outer eph) := by
    rw [messageExact]
    exact readMessageFields_frame hFrame
  obtain ⟨parsed, hp, _⟩ := retainedStatement request oldNonce g1 tom
    (readBindingTail readP256Compressed g1 tom) s
  let newParsed := { parsed with fields := nextFields }
  have hNewParsed : readParsedMessage request g1 tom nextMessage = some newParsed :=
    readParsedMessage_sameCredentialTom hOldFields hNextFields cred rfl hp
  let c := bindingCodec (reps := cfg.reps) request nonce g1 tom
  have newStmt : c.decodeMessage nextMessage = some newParsed.deviceMessage := by
    unfold DeviceCanonicalCodecs.decodeMessage
    change ((readParsedMessage request g1 tom nextMessage).map
      ParsedMessage.deviceMessage >>= fun m =>
        if m.pluginId = "ecdsa-pop/1".toUTF8 ∧ m.pluginIndex = c.request.pluginIndex ∧
          m.attributeName = c.request.attributeName ∧ m.params = c.request.params ∧
          m.nonce = c.request.nonce then some m else none) = _
    rw [hNewParsed]
    simp [newParsed, nextFields, ParsedMessage.deviceMessage, annexDeviceMessageFields, c, bindingCodec, codec,
      RegisteredRequest.fixed, bytes_octets]
  let oldCodec := bindingCodec (reps := cfg.reps) request oldNonce g1 tom
  have newFirst : c.readTail eph.tail = some (DeviceCanonicalCodecs.First.decoded oldCodec first) := by
    have oldFirst := oldCodec.first_decodes first
    rw [firstExact] at oldFirst
    exact oldFirst
  let next : c.Stmt := ⟨nextMessage, ⟨_, newStmt⟩⟩
  let nextFirst : c.First := ⟨eph.tail, ⟨_, newFirst⟩⟩
  have newKey : retainLogicalKey c (nextMessage, eph.tail) = some (next, nextFirst) := by
    unfold retainLogicalKey
    split
    · rfl
    · simp_all
  refine ⟨next, nextFirst, ?_, ?_⟩
  · have hNextFrame : frameDeviceMessage nextFields = some nextMessage := hFrameNext
    unfold retainAnnexEPH
    refine Option.bind_eq_some_iff.mpr ⟨eph, hEph, Option.bind_eq_some_iff.mpr ⟨nextMessage, hNextFrame, ?_⟩⟩
    unfold retainParsedEPH
    rw [← responses]
    simp [hNextFields, nextFields, annexDeviceMessageFields]
    exact Option.bind_eq_some_iff.mpr ⟨(next, nextFirst), newKey, rfl⟩
  · exact ⟨_, _, hOldFields, hNextFields, rfl, rfl⟩


theorem retainAnnexEPH_rebindRead {G1 Tom : Type} {limbs coreCount L : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L}
    {g1 : ByteArray → Option G1} {tom : ByteArray → Option Tom} {oldNonce proof : ByteArray} {outer : EnvelopeReadback}
    {s : (bindingCodec (reps := cfg.reps) request oldNonce g1 tom).Stmt}
    {first : (bindingCodec (reps := cfg.reps) request oldNonce g1 tom).First}
    {resp : DeviceResponses limbs cfg.reps}
    (read : retainAnnexEPH cfg request oldNonce g1 tom outer proof =
      some (s, first, resp)) (nonce : ByteArray) (w : (octets nonce).length < 256 ^ 4) :
    ∃ (next : (bindingCodec (reps := cfg.reps) request nonce g1 tom).Stmt)
      (nextFirst : (bindingCodec (reps := cfg.reps) request nonce g1 tom).First),
      retainAnnexEPH cfg request nonce g1 tom outer proof =
        some (next, nextFirst, resp) ∧
      ∃ oldFields nextFields, readMessageFields s.val = some oldFields ∧
        readMessageFields next.val = some nextFields ∧ oldFields.env = nextFields.env := by
  obtain ⟨next, nextFirst, h, oldFields, nextFields, hOld, hNext, oldEnv, nextEnv⟩ :=
    retainAnnexEPH_rebindEnvelopeAndNonce read nonce w outer rfl rfl
  exact ⟨next, nextFirst, h, oldFields, nextFields, hOld, hNext, oldEnv.trans nextEnv.symm⟩

end DeviceBinding.AcceptedTranscript
