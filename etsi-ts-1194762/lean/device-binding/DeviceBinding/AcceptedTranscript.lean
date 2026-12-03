-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.CanonicalDeviceKey

namespace DeviceBinding.AcceptedTranscript

abbrev Octets := List UInt8

def bytes (value : Octets) : ByteArray := ⟨value.toArray⟩
def octets (value : ByteArray) : Octets := value.data.toList

private def ascii (label : String) : Octets := octets label.toUTF8

private def takeExactly (width : Nat) (input : Octets) : Option (Octets × Octets) :=
  if width ≤ input.length then some (input.take width, input.drop width) else none

def unsigned (word : Octets) : Nat :=
  word.foldl (fun value byte => 256 * value + byte.toNat) 0

private def readWord (width : Nat) (input : Octets) : Option (Nat × Octets) := do
  let (word, rest) ← takeExactly width input
  pure (unsigned word, rest)

private def readVar (width : Nat) (input : Octets) : Option (Octets × Octets) := do
  let (size, rest) ← readWord width input
  takeExactly size rest

private def readLabel (expected : String) (input : Octets) : Option Octets := do
  let (label, rest) ← readVar 1 input
  if label = ascii expected then some rest else none

private def field (label : String) (input : Octets) : Option (Octets × Octets) := do
  let rest ← readLabel label input
  readVar 4 rest

private def lastField (label : String) (input : Octets) : Option Octets := do
  let (value, rest) ← field label input
  if rest.isEmpty then some value else none

private def fixedWord (width : Nat) (word : Octets) : Option Nat :=
  if word.length = width then some (unsigned word) else none

private def fields (label : String) : Nat → Octets → Option (List Octets)
  | 0, rest => if rest.isEmpty then some [] else none
  | n + 1, input => do
      let (value, rest) ← field label input
      let remaining ← fields label n rest
      pure (value :: remaining)

private def words (width : Nat) : Nat → Octets → Option (List Octets)
  | 0, rest => if rest.isEmpty then some [] else none
  | n + 1, input => do
      let (value, rest) ← takeExactly width input
      let remaining ← words width n rest
      pure (value :: remaining)

private theorem words_partition {width size : Nat} {input : Octets} {result : List Octets}
    (h : words width size input = some result) :
    result.length = size ∧ result.flatten = input ∧ ∀ word ∈ result, word.length = width := by
  induction size generalizing input result with
  | zero =>
      simp only [words] at h
      split at h <;> simp_all
  | succ size ih =>
      cases hs : takeExactly width input with
      | none => simp [words, hs] at h
      | some split =>
          cases split with
          | mk word rest =>
            obtain ⟨next, hnext, heq⟩ : ∃ next, words width size rest = some next ∧
                word :: next = result := by
              simpa [words, hs, Option.bind_eq_some_iff, Option.pure_def] using h
            obtain ⟨hlen, happend, hwidth⟩ := ih hnext
            unfold takeExactly at hs
            split at hs
            next hwidth' =>
              cases hs
              rw [← heq, List.length_cons, List.flatten_cons, hlen, happend, List.take_append_drop]
              refine ⟨rfl, rfl, ?_⟩
              intro w hw
              rcases List.mem_cons.mp hw with rfl | hw
              · rw [List.length_take, min_eq_left hwidth']
              · exact hwidth w hw
            next => cases hs

private def frameworkId := "ETSI-TS-119-476-2/BBS-CD/1"
private def frameworkPrefix := frameworkId ++ "/"
private def devicePrefix := frameworkPrefix ++ "ecdsa-pop/"

structure MessageFields where
  pluginId : Octets
  pluginIndex : Nat
  attributeName : Octets
  params : Octets
  env : Octets
  tom : Octets
  nonce : Octets
  nh : Octets

/-- The ordered A.7.2.6 `device-message` and inner `statement` transcript fields. -/
def readMessageFields (input : ByteArray) : Option MessageFields := do
  let rest ← readLabel (devicePrefix ++ "device-message") (octets input)
  let (stmt, rest) ← field "statement" rest
  let (nonce, rest) ← field "nv" rest
  let nh ← lastField "nh" rest
  if nh.length ≠ 32 then none else
  let rest ← readLabel (devicePrefix ++ "statement") stmt
  let (pluginId, rest) ← field "plugin" rest
  let (index, rest) ← field "plugin_index" rest
  let pluginIndex ← fixedWord 2 index
  let (attributeName, rest) ← field "attribute" rest
  let (params, rest) ← field "params" rest
  let (env, rest) ← field "env" rest
  let tom ← lastField "T" rest
  pure ⟨pluginId, pluginIndex, attributeName, params, env, tom, nonce, nh⟩

structure CredentialFields where
  schemaWidth : Nat
  committed : Octets
  points : Octets

private def readCredentialFields (input : Octets) : Option CredentialFields := do
  let rest ← readLabel (frameworkPrefix ++ "credential-statement") input
  let (_, rest) ← field "issuer_pk" rest
  let (_, rest) ← field "header" rest
  let (width, rest) ← field "L" rest
  let schemaWidth ← fixedWord 2 width
  let (_, rest) ← field "disclosed" rest
  let (committed, rest) ← field "committed" rest
  let points ← lastField "D" rest
  pure ⟨schemaWidth, committed, points⟩

/-- Select the credential named by the request in the A.7.1.8 environment. -/
def readCredential (credential : Nat) (env : Octets) : Option CredentialFields := do
  let rest ← readLabel (frameworkPrefix ++ "envelope-statement") env
  let (protocol, rest) ← field "protocol" rest
  if protocol ≠ ascii frameworkId then none else
  let (_, rest) ← field "ctx" rest
  let (count, rest) ← field "n_credentials" rest
  let count ← fixedWord 1 count
  let entries ← fields "credential" count rest
  let c ← entries[credential]?
  readCredentialFields c

private def exactVector {α : Type} (size : Nat) (values : List α) : Option (Fin size → α) :=
  if h : values.length = size then some fun i => values[i.val]'(h ▸ i.isLt) else none

/-- Read a fixed number of fixed-width words, covering all input octets. -/
def readVector {α : Type} (decode : Octets → Option α)
    (width count : Nat) (input : Octets) : Option (Fin count → α) := do
  let chunks ← words width count input
  let values ← chunks.mapM decode
  exactVector count values

private theorem exactVector_ofFn {α : Type} {size : Nat} {values : List α} {vec : Fin size → α}
    (h : exactVector size values = some vec) : List.ofFn vec = values := by
  unfold exactVector at h
  split at h
  next hlen =>
    cases h
    cases hlen
    exact List.ofFn_getElem
  next => cases h

theorem readVector_provenance {α : Type} {decode : Octets → Option α}
    {width count : Nat} {input : Octets} {vec : Fin count → α}
    (h : readVector decode width count input = some vec) :
    ∃ chunks : List Octets, chunks.length = count ∧ chunks.flatten = input ∧
      (∀ word ∈ chunks, word.length = width) ∧ chunks.mapM decode = some (List.ofFn vec) := by
  obtain ⟨chunks, hw, hrest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨values, hv, hvec⟩ := Option.bind_eq_some_iff.mp hrest
  obtain ⟨hlen, hflatten, hwidth⟩ := words_partition hw
  rw [← exactVector_ofFn hvec] at hv
  exact ⟨chunks, hlen, hflatten, hwidth, hv⟩

structure CoreView (G1 : Type) (schemaWidth coreCount : Nat) where
  indexes : Fin coreCount → Fin schemaWidth
  commitments : Fin coreCount → G1

private def checkedIndex (schemaWidth : Nat) (word : Octets) : Option (Fin schemaWidth) :=
  if h : unsigned word < schemaWidth then some ⟨unsigned word, h⟩ else none

private theorem checkedIndex_map {schemaWidth : Nat} {chunks : List Octets} {indexes : List (Fin schemaWidth)}
    (h : chunks.mapM (checkedIndex schemaWidth) = some indexes) :
    chunks.map unsigned = indexes.map Fin.val := by
  induction chunks generalizing indexes with
  | nil => simpa [Option.pure_def] using congrArg (Option.map (List.map Fin.val)) h
  | cons word rest ih =>
      rw [List.mapM_cons] at h
      obtain ⟨i, hchecked, hrest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tail, htail, heq⟩ := Option.bind_eq_some_iff.mp hrest
      have hi : unsigned word = i.val := by
        unfold checkedIndex at hchecked
        split at hchecked
        · exact congrArg Fin.val (Option.some.inj hchecked)
        · cases hchecked
      have : i :: tail = indexes := Option.some.inj heq
      rw [← this, List.map_cons, List.map_cons, hi, ih htail]

/-- Read the original signed indexes in `committed` and the parallel 48-byte point
    encodings in `D`. Curve decoding is supplied by the BLS group implementation. -/
def readCore {G1 : Type} (decodePoint : ByteArray → Option G1)
    (schemaWidth coreCount : Nat) (raw : CredentialFields) : Option (CoreView G1 schemaWidth coreCount) := do
  if raw.schemaWidth ≠ schemaWidth then none else
  let indexes ← readVector (checkedIndex schemaWidth) 2 coreCount raw.committed
  let points ← readVector (fun word => decodePoint (bytes word)) 48 coreCount raw.points
  pure ⟨indexes, points⟩

/-- The two vectors cover `committed` and `D` exactly with fixed-width words, in
    source order. Each decoded commitment comes from the corresponding point word. -/
theorem readCore_provenance {G1 : Type} {decodePoint : ByteArray → Option G1}
    {schemaWidth coreCount : Nat} {raw : CredentialFields} {view : CoreView G1 schemaWidth coreCount}
    (h : readCore decodePoint schemaWidth coreCount raw = some view) :
    raw.schemaWidth = schemaWidth ∧
    ∃ indexes points : List Octets,
      indexes.length = coreCount ∧ indexes.flatten = raw.committed ∧ (∀ word ∈ indexes, word.length = 2) ∧
      points.length = coreCount ∧ points.flatten = raw.points ∧ (∀ word ∈ points, word.length = 48) ∧
      indexes.map unsigned = (List.ofFn view.indexes).map Fin.val ∧
      points.mapM (fun word => decodePoint (bytes word)) = some (List.ofFn view.commitments) := by
  unfold readCore at h
  split at h
  next => cases h
  next hwidth =>
    refine ⟨not_ne_iff.mp hwidth, ?_⟩
    obtain ⟨idx, hidx, hrest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ps, hps, hview⟩ := Option.bind_eq_some_iff.mp hrest
    have heq : (⟨idx, ps⟩ : CoreView G1 schemaWidth coreCount) = view := Option.some.inj hview
    rw [← heq]
    obtain ⟨iw, hil, hir, hiw, hi⟩ := readVector_provenance hidx
    obtain ⟨pw, hpl, hpr, hpw, hp⟩ := readVector_provenance hps
    exact ⟨iw, pw, hil, hir, hiw, hpl, hpr, hpw, checkedIndex_map hi, hp⟩


private def findPosition {schemaWidth coreCount : Nat}
    (indexes : Fin coreCount → Fin schemaWidth) (signedIndex : Fin schemaWidth) : Option (Fin coreCount) :=
  (List.finRange coreCount).find? fun p => indexes p = signedIndex

private theorem findPosition_sound {schemaWidth coreCount : Nat}
    (indexes : Fin coreCount → Fin schemaWidth) {signedIndex : Fin schemaWidth} {p : Fin coreCount}
    (h : findPosition indexes signedIndex = some p) : indexes p = signedIndex :=
  of_decide_eq_true (List.find?_some (p := fun b => decide (indexes b = signedIndex)) h)

/-- The selected limb block and the full committed index vector of a registered request. -/
structure RequestLayout (limbs coreCount schemaWidth : Nat) where
  indexes : Fin coreCount → Fin schemaWidth
  limbsSignedIndex : Fin limbs → Fin schemaWidth
  position : Fin limbs → Fin coreCount
  atPosition : ∀ j, indexes (position j) = limbsSignedIndex j

/-- Compute the wire from the request's index vector and the issuer's limb block. -/
def requestLayout {limbs coreCount schemaWidth : Nat}
    (indexes : Fin coreCount → Fin schemaWidth) (signedIndex : Fin limbs → Fin schemaWidth) :
    Option (RequestLayout limbs coreCount schemaWidth) :=
  if h : ∀ j, (findPosition indexes (signedIndex j)).isSome then
    some ⟨indexes, signedIndex, fun j => (findPosition indexes (signedIndex j)).get (h j),
      fun j => findPosition_sound indexes (Option.some_get (h j)).symm⟩
  else none

theorem requestLayout_spec {limbs coreCount schemaWidth : Nat}
    {indexes : Fin coreCount → Fin schemaWidth} {signedIndex : Fin limbs → Fin schemaWidth}
    {layout : RequestLayout limbs coreCount schemaWidth} (h : requestLayout indexes signedIndex = some layout) :
    layout.indexes = indexes ∧ layout.limbsSignedIndex = signedIndex := by
  unfold requestLayout at h
  split at h
  · cases h
    exact ⟨rfl, rfl⟩
  · cases h

/-- The registered device attribute specifies the bit width of each limb.
This is independent of the total number of signed messages. -/
structure RegisteredDeviceAttribute (limbs : Nat) where
  bits : Nat
  bitsAllowed : bits = 64 ∨ bits = 96 ∨ bits = 128
  limbCount : limbs = 2 * ((256 + bits - 1) / bits)

/-- The final type index counts all signed messages in the credential. -/
structure RegisteredRequest (limbs coreCount schemaWidth : Nat) where
  pluginIndex : Nat
  credentialIndex : Nat
  attributeName : ByteArray
  params : ByteArray
  deviceAttribute : RegisteredDeviceAttribute limbs
  layout : RequestLayout limbs coreCount schemaWidth

/-- The nonce is supplied independently by the verifier starting this request. -/
def RegisteredRequest.fixed {limbs coreCount schemaWidth : Nat}
    (request : RegisteredRequest limbs coreCount schemaWidth) (nonce : ByteArray) :
    FixedDeviceRequest limbs coreCount :=
  ⟨request.pluginIndex, request.attributeName, request.params, nonce, request.layout.position⟩

private def readCheckedCore {G1 : Type} {limbs coreCount schemaWidth : Nat}
    (request : RegisteredRequest limbs coreCount schemaWidth) (decodePoint : ByteArray → Option G1)
    (env : Octets) : Option {view : CoreView G1 schemaWidth coreCount // view.indexes = request.layout.indexes} := do
  let raw ← readCredential request.credentialIndex env
  let core ← readCore decodePoint schemaWidth coreCount raw
  if h : List.ofFn core.indexes = List.ofFn request.layout.indexes then
    some ⟨core, List.ofFn_injective h⟩
  else none

/-- The typed projection carries the parsed credential, its checked request index vector,
    and the Tom points taken from the signed message's `T` field. -/
structure ParsedMessage (G1 Tom : Type) {limbs coreCount schemaWidth : Nat}
    (request : RegisteredRequest limbs coreCount schemaWidth) where
  fields : MessageFields
  core : CoreView G1 schemaWidth coreCount
  indexMatch : core.indexes = request.layout.indexes
  tom : Fin limbs → Tom

def readParsedMessage {G1 Tom : Type} {limbs coreCount schemaWidth : Nat}
    (request : RegisteredRequest limbs coreCount schemaWidth)
    (decodeG1 : ByteArray → Option G1) (decodeTom : ByteArray → Option Tom)
    (msg : ByteArray) : Option (ParsedMessage G1 Tom request) := do
  let fields ← readMessageFields msg
  let core ← readCheckedCore request decodeG1 fields.env
  let tom ← readVector (fun word => decodeTom (bytes word)) 33 limbs fields.tom
  pure ⟨fields, core.val, core.property, tom⟩

/-- The projections come from the selected credential of the decoded environment.
    The Tom vector is read from the matching statement's own `T` bytes. -/
theorem readParsedMessage_provenance {G1 Tom : Type} {limbs coreCount schemaWidth : Nat}
    {request : RegisteredRequest limbs coreCount schemaWidth}
    {decodeG1 : ByteArray → Option G1} {decodeTom : ByteArray → Option Tom}
    {msg : ByteArray} {parsed : ParsedMessage G1 Tom request}
    (h : readParsedMessage request decodeG1 decodeTom msg = some parsed) :
    readMessageFields msg = some parsed.fields ∧
      (∃ credential, readCredential request.credentialIndex parsed.fields.env = some credential ∧
        readCore decodeG1 schemaWidth coreCount credential = some parsed.core) ∧
      ∃ words : List Octets, words.length = limbs ∧ words.flatten = parsed.fields.tom ∧
        (∀ word ∈ words, word.length = 33) ∧
        words.mapM (fun word => decodeTom (bytes word)) = some (List.ofFn parsed.tom) := by
  obtain ⟨fields, hf, hrest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨core, hc, hrest⟩ := Option.bind_eq_some_iff.mp hrest
  obtain ⟨tom, ht, hparsed⟩ := Option.bind_eq_some_iff.mp hrest
  have heq : (⟨fields, core.val, core.property, tom⟩ : ParsedMessage G1 Tom request) = parsed :=
    Option.some.inj hparsed
  rw [← heq]
  refine ⟨hf, ?_, readVector_provenance ht⟩
  obtain ⟨raw, hr, hrest⟩ := Option.bind_eq_some_iff.mp hc
  obtain ⟨view, hv, heq⟩ := Option.bind_eq_some_iff.mp hrest
  refine ⟨raw, hr, ?_⟩
  split at heq
  · cases heq
    exact hv
  · cases heq

def ParsedMessage.deviceMessage {G1 Tom : Type} {limbs coreCount schemaWidth : Nat}
    {request : RegisteredRequest limbs coreCount schemaWidth} (parsed : ParsedMessage G1 Tom request) :
    DecodedDeviceMessage G1 Tom limbs coreCount :=
  ⟨bytes parsed.fields.pluginId, parsed.fields.pluginIndex, bytes parsed.fields.attributeName,
    bytes parsed.fields.params, bytes parsed.fields.env, bytes parsed.fields.nonce, bytes parsed.fields.nh,
    parsed.core.commitments, parsed.tom⟩

/-- Instantiate the canonical message reader with the concrete transcript decoder. -/
def codec {G1 Tom : Type} {limbs reps coreCount schemaWidth : Nat}
    (request : RegisteredRequest limbs coreCount schemaWidth) (nonce : ByteArray)
    (decodeG1 : ByteArray → Option G1) (decodeTom : ByteArray → Option Tom)
    (readTail : DeviceBindingTailBytes → Option (DeviceAnnouncementTail G1 Tom limbs reps)) :
    DeviceCanonicalCodecs G1 Tom limbs reps coreCount where
  request := request.fixed nonce
  readMessage msg := (readParsedMessage request decodeG1 decodeTom msg).map ParsedMessage.deviceMessage
  readTail := readTail

theorem codec_nonce {G1 Tom : Type} {limbs reps coreCount schemaWidth : Nat}
    (request : RegisteredRequest limbs coreCount schemaWidth) (nonce : ByteArray)
    (decodeG1 : ByteArray → Option G1) (decodeTom : ByteArray → Option Tom)
    (readTail : DeviceBindingTailBytes → Option (DeviceAnnouncementTail G1 Tom limbs reps)) :
    (codec request nonce decodeG1 decodeTom readTail).request.nonce = nonce := rfl

/-- The decoded index at every device wire position equals the issuer's original signed
    message index. The index vector was read from the same credential as the point vector. -/
theorem ParsedMessage.issuedIndex {G1 Tom : Type} {limbs coreCount schemaWidth : Nat}
    {request : RegisteredRequest limbs coreCount schemaWidth} (parsed : ParsedMessage G1 Tom request)
    (j : Fin limbs) : parsed.core.indexes (request.layout.position j) = request.layout.limbsSignedIndex j := by
  rw [parsed.indexMatch, request.layout.atPosition]

/-- The projections read by the core verifier. -/
def ParsedMessage.coreCommitments {G1 Tom : Type} {limbs coreCount schemaWidth : Nat}
    {request : RegisteredRequest limbs coreCount schemaWidth} (parsed : ParsedMessage G1 Tom request) : List G1 :=
  List.ofFn parsed.core.commitments

def ParsedMessage.committedIndexes {G1 Tom : Type} {limbs coreCount schemaWidth : Nat}
    {request : RegisteredRequest limbs coreCount schemaWidth} (parsed : ParsedMessage G1 Tom request) :
    List (Fin schemaWidth) := List.ofFn parsed.core.indexes

theorem ParsedMessage.committedIndexes_position {G1 Tom : Type} {limbs coreCount schemaWidth : Nat}
    {request : RegisteredRequest limbs coreCount schemaWidth} (parsed : ParsedMessage G1 Tom request)
    (j : Fin limbs) :
    parsed.committedIndexes[(request.layout.position j).val]'(by
      simpa only [ParsedMessage.committedIndexes, List.length_ofFn] using (request.layout.position j).isLt) =
      request.layout.limbsSignedIndex j := by
  simpa only [ParsedMessage.committedIndexes, List.getElem_ofFn] using parsed.issuedIndex j

section Codec

variable {G1 Tom : Type} {limbs reps coreCount schemaWidth : Nat}
variable (request : RegisteredRequest limbs coreCount schemaWidth) (nonce : ByteArray)
variable (decodeG1 : ByteArray → Option G1) (decodeTom : ByteArray → Option Tom)
variable (readTail : DeviceBindingTailBytes → Option (DeviceAnnouncementTail G1 Tom limbs reps))

local notation "C" => codec request nonce decodeG1 decodeTom readTail

/-- A retained canonical statement comes from the executable parser; the typed
    device view is its projection, including the same decoded commitment vector. -/
theorem retainedStatement (s : (C).Stmt) :
    ∃ parsed, readParsedMessage request decodeG1 decodeTom s.val = some parsed ∧
      DeviceCanonicalCodecs.Stmt.decoded C s = parsed.deviceMessage := by
  have h := (C).stmt_decodes s
  unfold DeviceCanonicalCodecs.decodeMessage at h
  have hr : (C).readMessage s.val =
      (readParsedMessage request decodeG1 decodeTom s.val).map ParsedMessage.deviceMessage := rfl
  rw [hr] at h
  cases hp : readParsedMessage request decodeG1 decodeTom s.val with
  | none => simp [hp] at h
  | some parsed =>
      refine ⟨parsed, rfl, ?_⟩
      rw [hp] at h
      change (if _ then some parsed.deviceMessage else none) =
        some (DeviceCanonicalCodecs.Stmt.decoded C s) at h
      split at h
      · exact (Option.some.inj h).symm
      · cases h

/-- Checked parser output gives the three device-side equalities needed by
    canonical wiring and pre-nonce authentication. The core side reads the
    commitment and signed index projections of this very same parse. -/
theorem retainedStatement_wiring (s : (C).Stmt) (bx : Nat) :
    ∃ parsed, readParsedMessage request decodeG1 decodeTom s.val = some parsed ∧
      (DeviceCanonicalCodecs.Stmt.decoded C s).nonce = nonce ∧
      parsed.coreCommitments = List.ofFn (DeviceCanonicalCodecs.Stmt.decoded C s).coreCommitments ∧
      (∃ hlen : parsed.committedIndexes.length = coreCount,
        ∀ j, parsed.committedIndexes[((C).request.corePosition j).val]'(by
          simpa only [hlen] using ((C).request.corePosition j).isLt) = request.layout.limbsSignedIndex j) ∧
      ((C).nativeStatement s bx).val.commitments =
        List.ofFn (fun j => parsed.core.commitments (request.layout.position j)) := by
  obtain ⟨parsed, hparse, hdecoded⟩ := retainedStatement request nonce decodeG1 decodeTom readTail s
  refine ⟨parsed, hparse, ((C).stmt_matches s).2.2.2.2, ?_, ?_, ?_⟩
  · simp only [hdecoded, ParsedMessage.coreCommitments, ParsedMessage.deviceMessage]
  · exact ⟨List.length_ofFn, parsed.committedIndexes_position⟩
  · change List.ofFn (fun j => (DeviceCanonicalCodecs.Stmt.decoded C s).coreCommitments
      (request.layout.position j)) = _
    rw [hdecoded]
    rfl

end Codec

end DeviceBinding.AcceptedTranscript
