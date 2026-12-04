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

end DeviceBinding.AcceptedTranscript
