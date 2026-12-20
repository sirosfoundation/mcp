-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.CanonicalDeviceKey

namespace DeviceBinding.AcceptedTranscript

abbrev Octets := List UInt8

def bytes (value : Octets) : ByteArray := ⟨value.toArray⟩
def octets (value : ByteArray) : Octets := value.data.toList

theorem bytes_octets (input : ByteArray) : bytes (octets input) = input := by
  cases input
  simp [bytes, octets]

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

structure CredentialReadback where
  issuerPk : Octets
  header : Octets
  disclosed : Octets
  core : CredentialFields

structure EnvelopeReadback where
  context : Octets
  credentials : List Octets

structure SelectedCredential where
  context : Octets
  credential : CredentialReadback

/-- Read the values of the original framed A.7.1.8 credential fields. `header` and
`disclosed` are the serialized field values, before any inner interpretation. -/
def readCredentialFields (input : Octets) : Option CredentialReadback := do
  let rest ← readLabel (frameworkPrefix ++ "credential-statement") input
  let (issuerPk, rest) ← field "issuer_pk" rest
  let (header, rest) ← field "header" rest
  let (width, rest) ← field "L" rest
  let schemaWidth ← fixedWord 2 width
  let (disclosed, rest) ← field "disclosed" rest
  let (committed, rest) ← field "committed" rest
  let points ← lastField "D" rest
  pure ⟨issuerPk, header, disclosed, ⟨schemaWidth, committed, points⟩⟩

/-- Read the outer A.7.1.8 context and exactly the declared credential entries. -/
def readEnvelope (env : Octets) : Option EnvelopeReadback := do
  let rest ← readLabel (frameworkPrefix ++ "envelope-statement") env
  let (protocol, rest) ← field "protocol" rest
  if protocol ≠ ascii frameworkId then none else
  let (context, rest) ← field "ctx" rest
  let (count, rest) ← field "n_credentials" rest
  let count ← fixedWord 1 count
  let entries ← fields "credential" count rest
  pure ⟨context, entries⟩

/-- Select the original credential frame at the request's zero-based index. -/
def readSelectedCredential (credential : Nat) (env : Octets) : Option SelectedCredential := do
  let outer ← readEnvelope env
  let entry ← outer.credentials[credential]?
  let inner ← readCredentialFields entry
  pure ⟨outer.context, inner⟩

/-- The existing core projection of the credential selected in the environment. -/
def readCredential (credential : Nat) (env : Octets) : Option CredentialFields :=
  (readSelectedCredential credential env).map (fun selected => selected.credential.core)

theorem readSelectedCredential_origin {credential : Nat} {env : Octets}
    {selected : SelectedCredential} (h : readSelectedCredential credential env = some selected) :
    ∃ (outer : EnvelopeReadback) (entry : Octets),
      readEnvelope env = some outer ∧ outer.context = selected.context ∧
      outer.credentials[credential]? = some entry ∧
      readCredentialFields entry = some selected.credential := by
  obtain ⟨outer, hou, hs⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨entry, he, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨inner, hi, hs⟩ := Option.bind_eq_some_iff.mp hs
  cases Option.some.inj hs
  exact ⟨outer, entry, hou, rfl, he, hi⟩

theorem readCredential_selection {credential : Nat} {env : Octets} {core : CredentialFields}
    (h : readCredential credential env = some core) :
    ∃ selected, readSelectedCredential credential env = some selected ∧
      selected.credential.core = core :=
  Option.map_eq_some_iff.mp h

/-- Compare the expected outer context and issuer-key bytes against the
    selected credential of the retained device message. -/
def checkCredentialScope (credential : Nat) (context issuerPk message : ByteArray) : Bool :=
  match readMessageFields message with
  | none => false
  | some fields =>
    match readSelectedCredential credential fields.env with
    | none => false
    | some selected => decide (bytes selected.context = context ∧
        bytes selected.credential.issuerPk = issuerPk)

theorem checkCredentialScope_spec {credential : Nat} {context issuerPk message : ByteArray} :
    checkCredentialScope credential context issuerPk message = true ↔
      ∃ fields selected, readMessageFields message = some fields ∧
        readSelectedCredential credential fields.env = some selected ∧
        bytes selected.context = context ∧ bytes selected.credential.issuerPk = issuerPk := by
  unfold checkCredentialScope
  cases hfields : readMessageFields message with
  | none => simp
  | some fields =>
    cases hselect : readSelectedCredential credential fields.env with
    | none => simp [hselect]
    | some selected => simp [hselect]

/-- Big-endian fixed-width digits. Values outside the width retain the low bytes. -/
def frameUint : Nat → Nat → Octets
  | 0, _ => []
  | width + 1, n => frameUint width (n / 256) ++ [UInt8.ofNat n]

theorem frameUint_length (width n : Nat) : (frameUint width n).length = width := by
  induction width generalizing n with
  | zero => rfl
  | succ width ih => simp [frameUint, ih]

theorem unsigned_frameUint (width n : Nat) (h : n < 256 ^ width) :
    unsigned (frameUint width n) = n := by
  induction width generalizing n with
  | zero => have hn : n = 0 := by simpa using h
            simp [frameUint, unsigned, hn]
  | succ width ih =>
      have hdiv : n / 256 < 256 ^ width :=
        (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr (by simpa [pow_succ] using h)
      have hbyte : (UInt8.ofNat n).toNat = n % 256 := UInt8.toNat_ofNat
      simp only [frameUint, unsigned, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change 256 * unsigned (frameUint width (n / 256)) + (UInt8.ofNat n).toNat = n
      rw [ih _ hdiv, hbyte]
      omega

theorem frameUint_unsigned (word : Octets) :
    frameUint word.length (unsigned word) = word := by
  induction word using List.reverseRecOn with
  | nil => rfl
  | append_singleton init b ih =>
      have hb : b.toNat < 256 := UInt8.toNat_lt b
      simp only [List.length_append, List.length_singleton, frameUint, unsigned,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      change frameUint init.length ((256 * unsigned init + b.toNat) / 256) ++
        [UInt8.ofNat (256 * unsigned init + b.toNat)] = init ++ [b]
      have hdiv : (256 * unsigned init + b.toNat) / 256 = unsigned init := by omega
      have hbyte : UInt8.ofNat (256 * unsigned init + b.toNat) = b := by
        apply UInt8.toNat_inj.mp
        have hmod : (UInt8.ofNat (256 * unsigned init + b.toNat)).toNat =
            (256 * unsigned init + b.toNat) % 256 := UInt8.toNat_ofNat
        rw [hmod]
        omega
      rw [hdiv, ih, hbyte]

private def framedLabel (name : String) : Octets :=
  frameUint 1 (ascii name).length ++ ascii name

private def framedField (name : String) (value : Octets) : Octets :=
  framedLabel name ++ (frameUint 4 value.length ++ value)

private theorem framedLabel_length (name : String) :
    (framedLabel name).length = 1 + (ascii name).length := by
  simp [framedLabel, frameUint_length]

private theorem framedField_length (name : String) (word : Octets) :
    (framedField name word).length = 5 + (ascii name).length + word.length := by
  simp only [framedField, framedLabel_length, List.length_append, frameUint_length]
  omega

private theorem takeExactly_append (value rest : Octets) :
    takeExactly value.length (value ++ rest) = some (value, rest) := by
  simp [takeExactly]

private theorem readWord_frameUint (width n : Nat) (rest : Octets) (h : n < 256 ^ width) :
    readWord width (frameUint width n ++ rest) = some (n, rest) := by
  have htake : takeExactly width (frameUint width n ++ rest) = some (frameUint width n, rest) := by
    simpa only [frameUint_length] using takeExactly_append (frameUint width n) rest
  simp [readWord, htake, unsigned_frameUint width n h]

private theorem readVar_frameUint (width : Nat) (value rest : Octets)
    (h : value.length < 256 ^ width) :
    readVar width (frameUint width value.length ++ (value ++ rest)) = some (value, rest) := by
  simp [readVar, readWord_frameUint width value.length _ h, takeExactly_append]

private theorem readLabel_framed (name : String) (rest : Octets) (h : (ascii name).length < 256) :
    readLabel name (framedLabel name ++ rest) = some rest := by
  have hwidth : (ascii name).length < 256 ^ 1 := by simpa using h
  simp [readLabel, framedLabel, List.append_assoc, readVar_frameUint 1 (ascii name) rest hwidth]

private theorem field_framed (name : String) (value rest : Octets)
    (hn : (ascii name).length < 256) (hv : value.length < 256 ^ 4) :
    field name (framedField name value ++ rest) = some (value, rest) := by
  simp [field, framedField, List.append_assoc, readLabel_framed name _ hn,
    readVar_frameUint 4 value rest hv]

private theorem lastField_framed (name : String) (value : Octets)
    (hn : (ascii name).length < 256) (hv : value.length < 256 ^ 4) :
    lastField name (framedField name value) = some value := by
  simpa [lastField] using
    congrArg (fun r : Option (Octets × Octets) => r.bind fun (v, tail) =>
      if tail.isEmpty then some v else none) (field_framed name value [] hn hv)

private theorem fixedWord_frameUint (width n : Nat) (h : n < 256 ^ width) :
    fixedWord width (frameUint width n) = some n := by
  simp [fixedWord, frameUint_length, unsigned_frameUint width n h]

private theorem fields_framed (name : String) (entries : List Octets)
    (hn : (ascii name).length < 256) (h : ∀ entry ∈ entries, entry.length < 256 ^ 4) :
    fields name entries.length (entries.flatMap (framedField name)) = some entries := by
  induction entries with
  | nil => rfl
  | cons first rest ih =>
      have hfirst := h first (List.mem_cons_self)
      have hrest := ih (fun entry he => h entry (List.mem_cons_of_mem _ he))
      simp [fields, field_framed name first _ hn hfirst, hrest]

private theorem takeExactly_origin {width : Nat} {input value rest : Octets}
    (h : takeExactly width input = some (value, rest)) :
    value.length = width ∧ value ++ rest = input := by
  unfold takeExactly at h
  split at h
  next hwidth =>
    cases h
    exact ⟨List.length_take_of_le hwidth, List.take_append_drop _ _⟩
  next => cases h

private theorem readWord_origin {width n : Nat} {input rest : Octets}
    (h : readWord width input = some (n, rest)) : frameUint width n ++ rest = input := by
  obtain ⟨⟨word, tail⟩, hsplit, hresult⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj hresult
  obtain ⟨hlen, hbytes⟩ := takeExactly_origin hsplit
  rw [← hlen, frameUint_unsigned]
  exact hbytes

private theorem readVar_origin {width : Nat} {input value rest : Octets}
    (h : readVar width input = some (value, rest)) :
    frameUint width value.length ++ (value ++ rest) = input := by
  obtain ⟨⟨n, tail⟩, hprefix, hrest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hlen, hbytes⟩ := takeExactly_origin hrest
  rw [hlen, hbytes]
  exact readWord_origin hprefix

private theorem readLabel_origin {name : String} {input rest : Octets}
    (h : readLabel name input = some rest) : framedLabel name ++ rest = input := by
  obtain ⟨⟨label, tail⟩, hframed, hcheck⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at hcheck
  split at hcheck
  next heq =>
    cases Option.some.inj hcheck
    subst label
    simpa [framedLabel, List.append_assoc] using readVar_origin hframed
  next => cases hcheck

private theorem field_origin {name : String} {input value rest : Octets}
    (h : field name input = some (value, rest)) : framedField name value ++ rest = input := by
  obtain ⟨tail, hname, hvalue⟩ := Option.bind_eq_some_iff.mp h
  simp only [framedField, List.append_assoc, readVar_origin hvalue, readLabel_origin hname]

private theorem lastField_origin {name : String} {input value : Octets}
    (h : lastField name input = some value) : framedField name value = input := by
  obtain ⟨⟨word, tail⟩, hfield, hrest⟩ := Option.bind_eq_some_iff.mp h
  cases tail with
  | nil =>
      have heq : word = value := Option.some.inj hrest
      subst word
      simpa using field_origin hfield
  | cons head tail => cases hrest

private theorem fixedWord_origin {width n : Nat} {word : Octets}
    (h : fixedWord width word = some n) : frameUint width n = word := by
  unfold fixedWord at h
  split at h
  next hlen =>
    cases Option.some.inj h
    rw [← hlen, frameUint_unsigned]
  next => cases h

private theorem fields_origin {name : String} {count : Nat} {input : Octets} {entries : List Octets}
    (h : fields name count input = some entries) :
    entries.length = count ∧ entries.flatMap (framedField name) = input := by
  induction count generalizing input entries with
  | zero =>
      cases input <;> simp [fields] at h
      cases h
      exact ⟨rfl, rfl⟩
  | succ count ih =>
      obtain ⟨⟨word, tail⟩, hfield, hrest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨more, htail, hentries⟩ := Option.bind_eq_some_iff.mp hrest
      cases Option.some.inj hentries
      obtain ⟨hlen, hbytes⟩ := ih htail
      simp [hlen, hbytes, field_origin hfield]

/-- A.7.1.7 request context from the verifier audience and encoded request body. -/
def frameRequestContext (audience body : Octets) : Octets :=
  framedLabel (frameworkPrefix ++ "request-context") ++
  framedField "protocol" (ascii frameworkId) ++ framedField "audience" audience ++
  framedField "body" body

/-- The request context adds fixed labels to the audience and body. -/
theorem frameRequestContext_length (audience body : Octets) :
    (frameRequestContext audience body).length = 104 + audience.length + body.length := by
  simp only [frameRequestContext, List.length_append, framedField_length, framedLabel_length]
  change 43 + (13 + 26) + (13 + audience.length) + (9 + body.length) = _
  omega

/-- A.7.1.7 presentation header used by the BBS proof. -/
def framePresentationHeader (nonce context : Octets) : Octets :=
  framedLabel (frameworkPrefix ++ "presentation-header") ++ framedField "nv" nonce ++ framedField "ctx" context

/-- The nonce is carried as a separately length-prefixed field in the BBS
    presentation header. The equality also identifies the original context. -/
theorem framePresentationHeader_inj {nonce context otherNonce otherContext : Octets}
    (width : nonce.length < 256 ^ 4) (otherWidth : otherNonce.length < 256 ^ 4)
    (equal : framePresentationHeader nonce context = framePresentationHeader otherNonce otherContext) :
    nonce = otherNonce ∧ context = otherContext := by
  simp only [framePresentationHeader, List.append_assoc] at equal
  have tail := List.append_cancel_left equal
  have left := field_framed "nv" nonce (framedField "ctx" context) (by decide) width
  have right := field_framed "nv" otherNonce (framedField "ctx" otherContext) (by decide) otherWidth
  rw [tail, right] at left
  have fieldsEqual := Option.some.inj left
  refine ⟨(congrArg Prod.fst fieldsEqual).symm, ?_⟩
  have ctx := congrArg Prod.snd fieldsEqual
  simp only [framedField] at ctx
  have words := List.append_cancel_left ctx
  exact ((List.append_inj words (by simp [frameUint_length])).2).symm

private def frameDeviceStatement (m : MessageFields) : Octets :=
  framedLabel (devicePrefix ++ "statement") ++ framedField "plugin" m.pluginId ++
  framedField "plugin_index" (frameUint 2 m.pluginIndex) ++
  framedField "attribute" m.attributeName ++ framedField "params" m.params ++
  framedField "env" m.env ++ framedField "T" m.tom

/-- Build the A.7.2.6 signing input from its known field values. Return `none`
    when the values exceed the width of their framing or the holder nonce has
    the wrong length. -/
def frameDeviceMessage (m : MessageFields) : Option ByteArray :=
  if m.pluginIndex < 256 ^ 2 ∧ m.pluginId.length < 256 ^ 4 ∧
      m.attributeName.length < 256 ^ 4 ∧ m.params.length < 256 ^ 4 ∧
      m.env.length < 256 ^ 4 ∧ m.tom.length < 256 ^ 4 ∧
      (frameDeviceStatement m).length < 256 ^ 4 ∧ m.nonce.length < 256 ^ 4 ∧
      m.nh.length = 32 then
    some (bytes (framedLabel (devicePrefix ++ "device-message") ++
      framedField "statement" (frameDeviceStatement m) ++ framedField "nv" m.nonce ++
      framedField "nh" m.nh))
  else none

/-- Explicit field sizes guarantee the signing message has a nonempty frame,
including enough room for the nested statement's fixed labels. -/
theorem frameDeviceMessage_of_lengths (m : MessageFields) (index : m.pluginIndex < 256 ^ 2)
    (payload : 116 + m.pluginId.length + m.attributeName.length + m.params.length + m.env.length +
      m.tom.length < 256 ^ 4) (nonce : m.nonce.length < 256 ^ 4) (holder : m.nh.length = 32) :
    ∃ message, frameDeviceMessage m = some message ∧ 0 < message.size := by
  have hStatement : (frameDeviceStatement m).length = 116 + m.pluginId.length + m.attributeName.length +
      m.params.length + m.env.length + m.tom.length := by
    simp only [frameDeviceStatement, List.length_append, framedField_length, framedLabel_length, frameUint_length]
    change 47 + (11 + m.pluginId.length) + (17 + 2) + (14 + m.attributeName.length) +
      (11 + m.params.length) + (8 + m.env.length) + (6 + m.tom.length) = _
    omega
  unfold frameDeviceMessage
  refine ⟨_, ite_eq_left ⟨index, by omega, by omega, by omega, by omega, by omega, hStatement ▸ payload,
    nonce, holder⟩, ?_⟩
  simp only [bytes, ByteArray.size, List.size_toArray, List.length_append, framedField_length, framedLabel_length]
  omega

/-- Only the public nonce width is new when framing the same inner
    statement and holder nonce at another admitted request nonce. -/
theorem frameDeviceMessage_rebindNonce {fields : MessageFields} {message : ByteArray}
    (read : frameDeviceMessage fields = some message) (nonce : Octets) (width : nonce.length < 256 ^ 4) :
    ∃ rebound, frameDeviceMessage { fields with nonce := nonce } = some rebound := by
  unfold frameDeviceMessage at read ⊢
  split at read
  next fits =>
    obtain ⟨pluginIndex, plugin, attributeWidth, params, env, tom, statement, _, holder⟩ := fits
    refine ⟨_, ite_eq_left ?_⟩
    exact ⟨pluginIndex, plugin, attributeWidth, params, env, tom, statement, width, holder⟩
  next => cases read

/-- Replacing an envelope by equal-width bytes preserves the framing bounds
    of the device signing input, including its nested statement. -/
theorem frameDeviceMessage_rebindEnvelope {fields : MessageFields} {message : ByteArray}
    (read : frameDeviceMessage fields = some message) (env : Octets)
    (width : env.length = fields.env.length) :
    ∃ rebound, frameDeviceMessage { fields with env := env } = some rebound := by
  unfold frameDeviceMessage at read ⊢
  split at read
  next fits =>
    refine ⟨_, ite_eq_left ?_⟩
    simpa only [frameDeviceStatement, framedField, List.length_append, frameUint_length, width] using fits
  next => cases read

theorem frameDeviceMessage_env_bound {fields : MessageFields} {message : ByteArray}
    (read : frameDeviceMessage fields = some message) : fields.env.length < 256 ^ 4 := by
  unfold frameDeviceMessage at read
  split at read
  next fits => exact fits.2.2.2.2.1
  next => cases read

theorem readMessageFields_frame {m : MessageFields} {message : ByteArray}
    (h : frameDeviceMessage m = some message) : readMessageFields message = some m := by
  unfold frameDeviceMessage at h
  split at h
  next hw =>
    obtain ⟨hi, hp, ha, hparams, he, ht, hstmt, hn, hnh⟩ := hw
    cases Option.some.inj h
    have hindex : (frameUint 2 m.pluginIndex).length < 256 ^ 4 := by
      rw [frameUint_length]
      decide
    have hnhBound : m.nh.length < 256 ^ 4 := by rw [hnh]; decide
    simp [readMessageFields, octets, bytes, List.append_assoc,
      readLabel_framed (devicePrefix ++ "device-message") _ (by decide),
      field_framed "statement" _ _ (by decide) hstmt, field_framed "nv" _ _ (by decide) hn,
      lastField_framed "nh" _ (by decide) hnhBound, hnh]
    simp [frameDeviceStatement, List.append_assoc,
      readLabel_framed (devicePrefix ++ "statement") _ (by decide),
      field_framed "plugin" _ _ (by decide) hp, field_framed "plugin_index" _ _ (by decide) hindex,
      fixedWord_frameUint 2 _ hi, field_framed "attribute" _ _ (by decide) ha,
      field_framed "params" _ _ (by decide) hparams, field_framed "env" _ _ (by decide) he,
      lastField_framed "T" _ (by decide) ht]
  next => cases h

private def signingFrameBE (width value : Nat) : ByteArray :=
  ⟨Array.ofFn fun i : Fin width => UInt8.ofNat (value >>> (8 * (width - 1 - i.val)))⟩

private theorem frameUint_eq_signingFrameBE (width value : Nat) :
    frameUint width value = octets (signingFrameBE width value) := by
  induction width generalizing value with
  | zero => rfl
  | succ width ih =>
    simp only [octets, signingFrameBE, Array.toList_ofFn] at ih ⊢
    rw [frameUint, ih, List.ofFn_succ_last]
    congr 1
    · congr 1
      funext i
      simp only [Fin.val_castSucc]
      have hShift : 8 * (width + 1 - 1 - i.val) = 8 + 8 * (width - 1 - i.val) := by omega
      rw [hShift, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow value 8]
    · simp [Fin.val_last]

private theorem bytes_frameUint_signingFrameBE (width value : Nat) :
    bytes (frameUint width value) = signingFrameBE width value := by
  rw [frameUint_eq_signingFrameBE, bytes_octets]

private theorem bytes_append_octets (a b : Octets) : bytes (a ++ b) = bytes a ++ bytes b := by
  ext1
  simp only [bytes, ByteArray.data_append, ← Array.toList_inj, Array.toList_append]

/-- Packing octets preserves their length. -/
theorem bytes_size_octets (a : Octets) : (bytes a).size = a.length := by
  simp [bytes, ByteArray.size]

/-- Unpacking a byte array preserves its size. -/
theorem octets_length_byteArray (a : ByteArray) : (octets a).length = a.size := by
  exact Array.length_toList

private def appendSigningFrameField (acc : ByteArray) (field : String × ByteArray) : ByteArray :=
  let label := field.1.toUTF8
  let value := field.2
  acc ++ signingFrameBE 1 label.size ++ label ++ signingFrameBE 4 value.size ++ value

/-- The outer A.7.2.6 unsigned signing frame, in the ByteArray form used by
    the shared SHA observer. This is a byte address before hashing. -/
def annexSigningMessageAddress (statement nonce holderNonce : ByteArray) : ByteArray :=
  let dst := "ETSI-TS-119-476-2/BBS-CD/1/ecdsa-pop/device-message".toUTF8
  [("statement", statement), ("nv", nonce), ("nh", holderNonce)].foldl appendSigningFrameField
    (signingFrameBE 1 dst.size ++ dst)

/-- A successful concrete encoder supplies the exact observer-style framing
    and the original 32-byte holder nonce, without decoding a new message. -/
theorem frameDeviceMessage_signingAddress {fields : MessageFields} {message : ByteArray}
    (h : frameDeviceMessage fields = some message) :
    ∃ statement : ByteArray, message = annexSigningMessageAddress statement (bytes fields.nonce) (bytes fields.nh) ∧
      (bytes fields.nh).size = 32 := by
  unfold frameDeviceMessage at h
  split at h
  next fits =>
    have hMessage := Option.some.inj h
    refine ⟨bytes (frameDeviceStatement fields), hMessage.symm.trans ?_, ?_⟩
    · simp only [annexSigningMessageAddress, appendSigningFrameField, List.foldl_cons, List.foldl_nil,
        framedLabel, framedField, bytes_append_octets, bytes_frameUint_signingFrameBE,
        bytes_size_octets, ascii, octets_length_byteArray, bytes_octets, ByteArray.append_assoc]
      rfl
    · rw [bytes_size_octets]
      exact fits.2.2.2.2.2.2.2.2
  next => cases h

/-- A.7.1.8 credential framing on already serialized public field values. Widths of
    caller-supplied values are the side conditions of the readback lemma. -/
def frameCredential (c : CredentialReadback) : Octets :=
  framedLabel (frameworkPrefix ++ "credential-statement") ++
  framedField "issuer_pk" c.issuerPk ++ framedField "header" c.header ++
  framedField "L" (frameUint 2 c.core.schemaWidth) ++ framedField "disclosed" c.disclosed ++
  framedField "committed" c.core.committed ++ framedField "D" c.core.points

/-- A.7.1.8 framing on a raw request context and serialized credential frames. -/
def frameEnvelope (outer : EnvelopeReadback) : Octets :=
  framedLabel (frameworkPrefix ++ "envelope-statement") ++
  framedField "protocol" (ascii frameworkId) ++ framedField "ctx" outer.context ++
  framedField "n_credentials" (frameUint 1 outer.credentials.length) ++
  outer.credentials.flatMap (framedField "credential")

/-- The credential frame's variable-width fields and its fixed overhead. -/
theorem frameCredential_length (c : CredentialReadback) :
    (frameCredential c).length = 115 + c.issuerPk.length + c.header.length + c.disclosed.length +
      c.core.committed.length + c.core.points.length := by
  simp only [frameCredential, List.length_append, framedField_length, framedLabel_length, frameUint_length]
  change 48 + (14 + c.issuerPk.length) + (11 + c.header.length) + (6 + 2) + (14 + c.disclosed.length) +
    (14 + c.core.committed.length) + (6 + c.core.points.length) = _
  omega

/-- The envelope bound for one registered credential and its exact request context. -/
theorem frameEnvelope_single_length (context credential : Octets) :
    (frameEnvelope ⟨context, [credential]⟩).length = 127 + context.length + credential.length := by
  simp only [frameEnvelope, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
    framedField_length, framedLabel_length, frameUint_length]
  change 46 + (13 + 26) + (8 + context.length) + (18 + 1) + (15 + credential.length) = _
  omega

theorem readCredentialFields_frame (c : CredentialReadback)
    (hwidth : c.core.schemaWidth < 256 ^ 2)
    (hpk : c.issuerPk.length < 256 ^ 4) (hheader : c.header.length < 256 ^ 4)
    (hdisclosed : c.disclosed.length < 256 ^ 4) (hcommitted : c.core.committed.length < 256 ^ 4)
    (hpoints : c.core.points.length < 256 ^ 4) :
    readCredentialFields (frameCredential c) = some c := by
  have hL : (frameUint 2 c.core.schemaWidth).length < 256 ^ 4 := by
    rw [frameUint_length]
    decide
  simp [readCredentialFields, frameCredential, List.append_assoc,
    readLabel_framed (frameworkPrefix ++ "credential-statement") _ (by decide),
    field_framed "issuer_pk" _ _ (by decide) hpk, field_framed "header" _ _ (by decide) hheader,
    field_framed "L" _ _ (by decide) hL, fixedWord_frameUint 2 _ hwidth,
    field_framed "disclosed" _ _ (by decide) hdisclosed,
    field_framed "committed" _ _ (by decide) hcommitted, lastField_framed "D" _ (by decide) hpoints]

theorem readCredentialFields_frame_of_length (c : CredentialReadback)
    (hwidth : c.core.schemaWidth < 256 ^ 2) (hlen : (frameCredential c).length < 256 ^ 4) :
    readCredentialFields (frameCredential c) = some c := by
  simp only [frameCredential, framedField, List.length_append, frameUint_length] at hlen
  exact readCredentialFields_frame c hwidth (by omega) (by omega) (by omega) (by omega) (by omega)

theorem frameCredential_header_length_le (c : CredentialReadback) :
    c.header.length ≤ (frameCredential c).length := by
  simp only [frameCredential, framedField, List.length_append, frameUint_length]
  omega

theorem readEnvelope_frame (outer : EnvelopeReadback)
    (hcount : outer.credentials.length < 256)
    (hcontext : outer.context.length < 256 ^ 4)
    (hentries : ∀ entry ∈ outer.credentials, entry.length < 256 ^ 4) :
    readEnvelope (frameEnvelope outer) = some outer := by
  have hcountWord : (frameUint 1 outer.credentials.length).length < 256 ^ 4 := by
    rw [frameUint_length]
    decide
  have hc : outer.credentials.length < 256 ^ 1 := by simpa using hcount
  simp [readEnvelope, frameEnvelope, List.append_assoc,
    readLabel_framed (frameworkPrefix ++ "envelope-statement") _ (by decide),
    field_framed "protocol" _ _ (by decide) (by decide : (ascii frameworkId).length < 256 ^ 4),
    field_framed "ctx" _ _ (by decide) hcontext,
    field_framed "n_credentials" _ _ (by decide) hcountWord, fixedWord_frameUint 1 _ hc,
    fields_framed "credential" _ (by decide) hentries]

/-- Reframing a successfully decoded credential reproduces its exact octets. -/
theorem readCredentialFields_reframe {input : Octets} {c : CredentialReadback}
    (h : readCredentialFields input = some c) : frameCredential c = input := by
  obtain ⟨_, hlabel, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, hpk, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, hheader, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, hwidth, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, hfixed, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, hdisclosed, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, hcommitted, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, hpoints, h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  simp [frameCredential, List.append_assoc, fixedWord_origin hfixed, lastField_origin hpoints,
    field_origin hcommitted, field_origin hdisclosed, field_origin hwidth, field_origin hheader,
    field_origin hpk, readLabel_origin hlabel]

/-- Reframing a successfully decoded envelope reproduces its context, declared
    count, and all credential frames in their original order. -/
theorem readEnvelope_reframe {env : Octets} {outer : EnvelopeReadback}
    (h : readEnvelope env = some outer) : frameEnvelope outer = env := by
  obtain ⟨_, hlabel, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, hprotocol, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · cases h
  next hmatch =>
    obtain ⟨⟨_, _⟩, hcontext, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_, _⟩, hcount, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, hfixed, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, hentries, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    obtain ⟨hlen, hbytes⟩ := fields_origin hentries
    change ¬ _ at hmatch
    simp [frameEnvelope, List.append_assoc, hlen, fixedWord_origin hfixed, hbytes,
      field_origin hcount, field_origin hcontext, ← not_ne_iff.mp hmatch, field_origin hprotocol,
      readLabel_origin hlabel]

theorem frameEnvelope_context_width (outer : EnvelopeReadback) (ctx : Octets)
    (width : ctx.length = outer.context.length) :
    (frameEnvelope {outer with context := ctx}).length = (frameEnvelope outer).length := by
  simp only [frameEnvelope, framedField, List.length_append, frameUint_length, width]

theorem frameEnvelope_context_le (outer : EnvelopeReadback) :
    outer.context.length ≤ (frameEnvelope outer).length := by
  simp only [frameEnvelope, framedField, List.length_append, frameUint_length]
  omega

/-- Replace only the context prefix of a successfully parsed envelope.
    The original credential count and serialized credential suffix reparse. -/
theorem readEnvelope_rebindContext {env : Octets} {outer : EnvelopeReadback}
    (read : readEnvelope env = some outer) (ctx : Octets) (width : ctx.length < 256 ^ 4) :
    readEnvelope (frameEnvelope {outer with context := ctx}) = some {outer with context := ctx} := by
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · cases h
  next =>
    obtain ⟨⟨_, tail⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨count, _⟩, hcount, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, hfixed, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, hentries, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    obtain ⟨hlen, hbytes⟩ := fields_origin hentries
    simp [readEnvelope, frameEnvelope, List.append_assoc, hlen, fixedWord_origin hfixed, hbytes,
      field_origin hcount, readLabel_framed (frameworkPrefix ++ "envelope-statement") _ (by decide),
      field_framed "protocol" _ _ (by decide) (by decide : (ascii frameworkId).length < 256 ^ 4),
      field_framed "ctx" _ _ (by decide) width, hcount, hfixed, hentries]

/-- For any registered credential selector, the framed outer context and the
    issuer key, header, and disclosures of that entry are recovered together. -/
theorem readSelectedCredential_frame {k : Nat} {outer : EnvelopeReadback}
    {c : CredentialReadback} (hentry : outer.credentials[k]? = some (frameCredential c))
    (houter : readEnvelope (frameEnvelope outer) = some outer)
    (hinner : readCredentialFields (frameCredential c) = some c) :
    readSelectedCredential k (frameEnvelope outer) = some ⟨outer.context, c⟩ := by
  simp [readSelectedCredential, houter, hentry, hinner]

def bbsApiId : Octets := ascii "BBS_BLS12381G1_XMD:SHA-256_SSWU_RO_H2G_HM2S_S2S_"

/-- A.7.1.5 credential header formed independently from the issuer's encoded
    schema and its signed message count, for the A.5.2.1 SHA-256 suite. -/
def frameCredentialHeader (schemaWidth : Nat) (schema : Octets) : Octets :=
  framedLabel (frameworkPrefix ++ "credential-header") ++
  framedField "protocol" (ascii frameworkId) ++ framedField "api_id" bbsApiId ++
  framedField "L" (frameUint 2 schemaWidth) ++ framedField "schema" schema

/-- Check the complete A.7.1.5 framing and expose its message count and schema bytes. -/
def readCredentialHeader (header : Octets) : Option (Nat × Octets) := do
  let rest ← readLabel (frameworkPrefix ++ "credential-header") header
  let (protocol, rest) ← field "protocol" rest
  let (apiId, rest) ← field "api_id" rest
  if protocol ≠ ascii frameworkId ∨ apiId ≠ bbsApiId then none else
  let (width, rest) ← field "L" rest
  let schemaWidth ← fixedWord 2 width
  let schema ← lastField "schema" rest
  pure (schemaWidth, schema)

/-- The header adds a fixed protocol, API, schema width and label overhead. -/
theorem frameCredentialHeader_length (schemaWidth : Nat) (schema : Octets) :
    (frameCredentialHeader schemaWidth schema).length = 162 + schema.length := by
  simp only [frameCredentialHeader, List.length_append, framedField_length, framedLabel_length, frameUint_length]
  change 45 + (13 + 26) + (11 + 48) + (6 + 2) + (11 + schema.length) = _
  omega

theorem readCredentialHeader_frame (schemaWidth : Nat) (schema : Octets)
    (hwidth : schemaWidth < 256 ^ 2) (hschema : schema.length < 256 ^ 4) :
    readCredentialHeader (frameCredentialHeader schemaWidth schema) = some (schemaWidth, schema) := by
  have hL : (frameUint 2 schemaWidth).length < 256 ^ 4 := by
    rw [frameUint_length]
    decide
  simp [readCredentialHeader, frameCredentialHeader, List.append_assoc,
    readLabel_framed (frameworkPrefix ++ "credential-header") _ (by decide),
    field_framed "protocol" _ _ (by decide) (by decide : (ascii frameworkId).length < 256 ^ 4),
    field_framed "api_id" _ _ (by decide) (by decide : bbsApiId.length < 256 ^ 4),
    field_framed "L" _ _ (by decide) hL, fixedWord_frameUint 2 _ hwidth,
    lastField_framed "schema" _ (by decide) hschema]

theorem readCredentialHeader_frame_of_length (schemaWidth : Nat) (schema : Octets)
    (hwidth : schemaWidth < 256 ^ 2)
    (hlen : (frameCredentialHeader schemaWidth schema).length < 256 ^ 4) :
    readCredentialHeader (frameCredentialHeader schemaWidth schema) = some (schemaWidth, schema) := by
  simp only [frameCredentialHeader, framedField, List.length_append, frameUint_length] at hlen
  exact readCredentialHeader_frame schemaWidth schema hwidth (by omega)

private def frameDisclosure {schemaWidth : Nat} (entry : Fin schemaWidth × BLSScalar) : Octets :=
  frameUint 2 entry.1.val ++ frameUint 32 entry.2.val

/-- A.7.1.8 disclosures in their given order, as `u16(index) || I2OSP(scalar, 32)`. -/
def frameDisclosures {schemaWidth : Nat} (entries : List (Fin schemaWidth × BLSScalar)) : Octets :=
  entries.flatMap frameDisclosure

private def readDisclosureWords (schemaWidth : Nat) :
    Nat → Octets → Option (List (Fin schemaWidth × BLSScalar))
  | 0, rest => if rest.isEmpty then some [] else none
  | n + 1, input => do
      let (index, rest) ← readWord 2 input
      let (scalar, rest) ← readWord 32 rest
      if hi : index < schemaWidth then
        if scalar < blsOrder then
          let tail ← readDisclosureWords schemaWidth n rest
          pure ((⟨index, hi⟩, (scalar : BLSScalar)) :: tail)
        else none
      else none

/-- Recover the ascending signed indexes and canonical BLS scalar values from
    the complete disclosure field, with no modular reduction of input words. -/
def readDisclosures (schemaWidth : Nat) (input : Octets) :
    Option (List (Fin schemaWidth × BLSScalar)) := do
  let entries ← readDisclosureWords schemaWidth (input.length / 34) input
  if entries.Pairwise (fun left right => left.1 < right.1) then some entries else none

/-- Each disclosed index and scalar occupies 34 octets. -/
theorem frameDisclosures_length {schemaWidth : Nat}
    (entries : List (Fin schemaWidth × BLSScalar)) :
    (frameDisclosures entries).length = entries.length * 34 := by
  induction entries with
  | nil => rfl
  | cons first rest ih =>
    change (frameDisclosure first ++ frameDisclosures rest).length = (rest.length + 1) * 34
    simp [frameDisclosure, frameUint_length, ih, Nat.succ_mul, Nat.add_comm, ← Nat.add_assoc]

private theorem readDisclosureWords_frame {schemaWidth : Nat}
    (entries : List (Fin schemaWidth × BLSScalar)) (hwidth : schemaWidth ≤ 256 ^ 2) :
    readDisclosureWords schemaWidth entries.length (frameDisclosures entries) = some entries := by
  let _ : NeZero blsOrder := ⟨by decide⟩
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      have hindex := entry.1.isLt
      have hscalar := ZMod.val_lt entry.2
      have hindexWidth := hindex.trans_le hwidth
      have hscalarWidth := hscalar.trans (by decide : blsOrder < 256 ^ 32)
      change readDisclosureWords schemaWidth (rest.length + 1)
        (frameDisclosure entry ++ frameDisclosures rest) = some (entry :: rest)
      simp [frameDisclosure, List.append_assoc,
        readDisclosureWords, readWord_frameUint 2 _ _ hindexWidth,
        readWord_frameUint 32 _ _ hscalarWidth, hindex, hscalar, ih]

theorem readDisclosures_frame {schemaWidth : Nat}
    (entries : List (Fin schemaWidth × BLSScalar)) (hwidth : schemaWidth ≤ 256 ^ 2)
    (horder : entries.Pairwise (fun left right => left.1 < right.1)) :
    readDisclosures schemaWidth (frameDisclosures entries) = some entries := by
  simp [readDisclosures, frameDisclosures_length, readDisclosureWords_frame entries hwidth, horder]

theorem readDisclosures_ascending {schemaWidth : Nat} {input : Octets}
    {entries : List (Fin schemaWidth × BLSScalar)}
    (h : readDisclosures schemaWidth input = some entries) :
    entries.Pairwise (fun left right => left.1 < right.1) := by
  obtain ⟨parsed, _, hparsed⟩ := Option.bind_eq_some_iff.mp h
  split at hparsed
  · cases hparsed
    assumption
  · cases hparsed

/-- Construct the A.7.1.8 fields from the key, independently encoded schema,
    and typed disclosures used by the BBS verifier, plus its commitment view. -/
def credentialFromBbsInputs {schemaWidth : Nat} (issuerPk schema : Octets)
    (disclosures : List (Fin schemaWidth × BLSScalar)) (committed points : Octets) :
    CredentialReadback :=
  ⟨issuerPk, frameCredentialHeader schemaWidth schema, frameDisclosures disclosures,
    ⟨schemaWidth, committed, points⟩⟩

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

theorem flatMap_fixedLength {A : Type} (frame : A → Octets)
    {width : Nat} (wordLength : ∀ x, (frame x).length = width) (list : List A) :
    (list.flatMap frame).length = list.length * width := by
  induction list with
  | nil => simp
  | cons a tail ih => simp [wordLength, ih, Nat.succ_mul, Nat.add_comm]

/-- A fixed upper bound on row lengths also bounds their concatenation. -/
theorem flatMap_boundedLength {A : Type} (frame : A → Octets) (list : List A) (width : Nat)
    (bounded : ∀ x ∈ list, (frame x).length ≤ width) : (list.flatMap frame).length ≤ list.length * width := by
  induction list with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add (bounded a List.mem_cons_self)
      (ih fun x hx => bounded x (List.mem_cons_of_mem _ hx))).trans_eq (Nat.add_comm ..)

private theorem words_frame {width : Nat} {chunks : List Octets}
    (hWidth : ∀ word ∈ chunks, word.length = width) :
    words width chunks.length chunks.flatten = some chunks := by
  induction chunks with
  | nil => rfl
  | cons word rest ih =>
    have hHead : word.length = width := hWidth word List.mem_cons_self
    have hRead : takeExactly width (word ++ rest.flatten) = some (word, rest.flatten) := by
      simpa only [hHead] using takeExactly_append word rest.flatten
    have hTail := ih (fun w hw => hWidth w (List.mem_cons_of_mem _ hw))
    simp [words, hRead, hTail]

private theorem mapM_encode {α : Type} {decode : Octets → Option α} {encode : α → Octets}
    (values : List α) (hRead : ∀ value ∈ values, decode (encode value) = some value) :
    (values.map encode).mapM decode = some values := by
  induction values with
  | nil => rfl
  | cons value values ih =>
    have hHead := hRead value List.mem_cons_self
    have hTail := ih (fun s hs => hRead s (List.mem_cons_of_mem _ hs))
    simp [List.mapM_cons, hHead, hTail]

/-- Fixed-width encoding and pointwise inverse reads reconstruct the original
    dependent vector in its serialized order. -/
theorem readVector_frame {α : Type} {decode : Octets → Option α}
    {width count : Nat} (encode : α → Octets) (vec : Fin count → α)
    (hWidth : ∀ i, (encode (vec i)).length = width)
    (hRead : ∀ i, decode (encode (vec i)) = some (vec i)) :
    readVector decode width count ((List.ofFn vec).flatMap encode) = some vec := by
  let values := List.ofFn vec
  let chunks := values.map encode
  have hChunks : ∀ word ∈ chunks, word.length = width := by
    intro word hw
    obtain ⟨value, hm, rfl⟩ := List.mem_map.mp hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
    exact hWidth i
  have hWords : words width count (values.flatMap encode) = some chunks := by
    simpa [chunks, values, List.flatMap_def] using words_frame hChunks
  have hValues : chunks.mapM decode = some values := by
    apply mapM_encode
    intro value hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact hRead i
  have hVector : exactVector count values = some vec := by
    unfold exactVector
    split
    · congr
      funext i
      simp [values]
    next h => simp [values] at h
  exact Option.bind_eq_some_iff.mpr ⟨chunks, hWords,
    Option.bind_eq_some_iff.mpr ⟨values, hValues, hVector⟩⟩

/-- A point policy that retains every admitted word preserves any successful
    fixed-width vector read, including the original order of the values. -/
theorem readVector_refines {α : Type} {strict relaxed : Octets → Option α}
    {width count : Nat} {input : Octets} {vec : Fin count → α}
    (refines : ∀ {word value}, strict word = some value → relaxed word = some value)
    (h : readVector strict width count input = some vec) : readVector relaxed width count input = some vec := by
  have mapRefines : ∀ (words : List Octets) (values : List α),
      words.mapM strict = some values → words.mapM relaxed = some values := by
    intro words
    induction words with
    | nil => intro _ h; exact h
    | cons word words ih =>
      intro values h
      rw [List.mapM_cons] at h ⊢
      obtain ⟨value, hValue, hRest⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tail, hTail, hResult⟩ := Option.bind_eq_some_iff.mp hRest
      exact Option.bind_eq_some_iff.mpr ⟨value, refines hValue,
        Option.bind_eq_some_iff.mpr ⟨tail, ih tail hTail, hResult⟩⟩
  unfold readVector at h ⊢
  obtain ⟨chunks, hWords, hNext⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨values, hValues, hResult⟩ := Option.bind_eq_some_iff.mp hNext
  exact Option.bind_eq_some_iff.mpr ⟨chunks, hWords,
    Option.bind_eq_some_iff.mpr ⟨values, mapRefines chunks values hValues, hResult⟩⟩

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

/-- Re-read the core from its original schema width, big-endian signed
    indexes and ordered point words. -/
theorem readCore_frame {G1 : Type} {L coreCount : Nat} {raw : CredentialFields}
    {decodePoint : ByteArray → Option G1} (view : CoreView G1 L coreCount)
    (hSchema : raw.schemaWidth = L) (hLimit : L ≤ 256 ^ 2)
    (hIndexes : raw.committed = (List.ofFn view.indexes).flatMap (fun i => frameUint 2 i.val))
    (hPoints : readVector (fun word => decodePoint (bytes word)) 48 coreCount raw.points =
      some view.commitments) :
    readCore decodePoint L coreCount raw = some view := by
  have hIndexWord (i : Fin L) : checkedIndex L (frameUint 2 i.val) = some i := by
    unfold checkedIndex
    rw [unsigned_frameUint _ _ (i.isLt.trans_le hLimit), dite_eq_left i.isLt]
  have hi : readVector (checkedIndex L) 2 coreCount raw.committed = some view.indexes := by
    rw [hIndexes]
    exact @readVector_frame (Fin L) (checkedIndex L) 2 coreCount (fun i => frameUint 2 i.val)
      view.indexes (fun _ => frameUint_length _ _) (fun i => hIndexWord (view.indexes i))
  simp [readCore, hSchema, hi, hPoints]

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

theorem readCheckedCore_congr {G1 : Type} {limbs coreCount width : Nat}
    {request : RegisteredRequest limbs coreCount width} {g1 : ByteArray → Option G1}
    {env other : Octets}
    (same : readCredential request.credentialIndex env = readCredential request.credentialIndex other) :
    readCheckedCore request g1 env = readCheckedCore request g1 other := by
  simp only [readCheckedCore, same]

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

/-- The selected credential and the `T` vector are taken from the one
    original message. The index comparison uses the registered order. -/
theorem readParsedMessage_frame {G1 Tom : Type} {limbs coreCount L : Nat}
    {request : RegisteredRequest limbs coreCount L} {decodeG1 : ByteArray → Option G1}
    {decodeTom : ByteArray → Option Tom} {message : ByteArray} {fields : MessageFields}
    {raw : CredentialFields} (core : CoreView G1 L coreCount) (view : Fin limbs → Tom)
    (hFields : readMessageFields message = some fields)
    (hSelected : readCredential request.credentialIndex fields.env = some raw)
    (hCore : readCore decodeG1 L coreCount raw = some core)
    (hIndexes : core.indexes = request.layout.indexes)
    (hTom : readVector (fun word => decodeTom (bytes word)) 33 limbs fields.tom = some view) :
    readParsedMessage request decodeG1 decodeTom message = some ⟨fields,core,hIndexes,view⟩ := by
  simp [readParsedMessage, readCheckedCore, hFields, hSelected, hCore, hIndexes, hTom]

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

/-- The context and selected credential fields belong to the same environment
    whose core commitments were accepted by `readParsedMessage`. -/
theorem readParsedMessage_selectedCredential {G1 Tom : Type} {limbs coreCount schemaWidth : Nat}
    {request : RegisteredRequest limbs coreCount schemaWidth}
    {decodeG1 : ByteArray → Option G1} {decodeTom : ByteArray → Option Tom}
    {msg : ByteArray} {parsed : ParsedMessage G1 Tom request}
    (h : readParsedMessage request decodeG1 decodeTom msg = some parsed) :
    ∃ selected, readSelectedCredential request.credentialIndex parsed.fields.env = some selected ∧
      readCore decodeG1 schemaWidth coreCount selected.credential.core = some parsed.core := by
  obtain ⟨_, ⟨core, hselect, hcore⟩, _⟩ := readParsedMessage_provenance h
  obtain ⟨selected, hselected, heq⟩ := readCredential_selection hselect
  exact ⟨selected, hselected, heq ▸ hcore⟩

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

/-- Read the outer context and selected credential of a canonical statement
    retained by the verifier. These fields come from its decoded `env`. -/
theorem retainedStatement_selectedCredential (s : (C).Stmt) :
    ∃ parsed selected, readParsedMessage request decodeG1 decodeTom s.val = some parsed ∧
      readSelectedCredential request.credentialIndex
        (octets (DeviceCanonicalCodecs.Stmt.decoded C s).env) = some selected ∧
      readCore decodeG1 schemaWidth coreCount selected.credential.core = some parsed.core := by
  obtain ⟨parsed, hp, hd⟩ := retainedStatement request nonce decodeG1 decodeTom readTail s
  obtain ⟨selected, hs, hc⟩ := readParsedMessage_selectedCredential hp
  refine ⟨parsed, selected, hp, ?_, hc⟩
  simpa [hd, ParsedMessage.deviceMessage, bytes, octets] using hs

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
