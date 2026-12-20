-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.AcceptedConcreteWire

namespace DeviceBinding.AcceptedTranscript

open Socket

set_option exponentiation.threshold 1024

private def readFixed (width : Nat) (input : Octets) : Option (Octets × Octets) :=
  if width ≤ input.length then some (input.take width, input.drop width) else none

private theorem readFixed_exact {width : Nat} {input value rest : Octets}
    (h : readFixed width input = some (value, rest)) : value.length = width ∧ value ++ rest = input := by
  unfold readFixed at h
  split at h
  next hw =>
    cases h
    exact ⟨by simp [Nat.min_eq_left hw], List.take_append_drop _ _⟩
  next => cases h

private def readUint (width : Nat) (input : Octets) : Option (Nat × Octets) := do
  let (value, rest) ← readFixed width input
  pure (unsigned value, rest)

private theorem readUint_exact {width value : Nat} {input rest : Octets}
    (h : readUint width input = some (value, rest)) : frameUint width value ++ rest = input := by
  obtain ⟨⟨word, suffix⟩, hWord, hResult⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj hResult
  obtain ⟨hWidth, hInput⟩ := readFixed_exact hWord
  rw [← hWidth, frameUint_unsigned, hInput]

private def frameVar (width : Nat) (value : Octets) : Octets :=
  frameUint width value.length ++ value

private def readBounded (width maximum : Nat) (input : Octets) : Option (Octets × Octets) := do
  let (length, rest) ← readUint width input
  if maximum < length then none else readFixed length rest

private theorem readBounded_exact {width maximum : Nat} {input value rest : Octets}
    (h : readBounded width maximum input = some (value, rest)) : frameVar width value ++ rest = input := by
  obtain ⟨⟨length, suffix⟩, hLength, hValue⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at hValue
  split at hValue
  · cases hValue
  · obtain ⟨hWidth, hInput⟩ := readFixed_exact hValue
    rw [frameVar, hWidth, List.append_assoc, hInput, readUint_exact hLength]

private def readMany {A Shape : Type} (read : Shape → Octets → Option (A × Octets)) :
    List Shape → Octets → Option (List A × Octets)
  | [], input => some ([], input)
  | shape :: shapes, input => do
    let (a, rest) ← read shape input
    let (entries, rest) ← readMany read shapes rest
    pure (a :: entries, rest)

private theorem readMany_exact {A Shape : Type} {read : Shape → Octets → Option (A × Octets)}
    (frame : A → Octets) (hRead : ∀ {shape input a rest}, read shape input = some (a, rest) →
      frame a ++ rest = input)
    {shapes : List Shape} {input rest : Octets} {entries : List A}
    (h : readMany read shapes input = some (entries, rest)) :
    entries.length = shapes.length ∧ entries.flatMap frame ++ rest = input := by
  induction shapes generalizing input rest entries with
  | nil => cases h; exact ⟨rfl, rfl⟩
  | cons shape shapes ih =>
    obtain ⟨⟨a, suffix⟩, ha, hRest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨entries, rest⟩, hEntries, hEqual⟩ := Option.bind_eq_some_iff.mp hRest
    cases Option.some.inj hEqual
    obtain ⟨hLength, hTail⟩ := ih hEntries
    exact ⟨by simp [hLength], by simp [List.append_assoc, hTail, hRead ha]⟩

private theorem readMany_shapes {A Shape : Type} {read : Shape → Octets → Option (A × Octets)}
    (shapeOf : A → Shape) (hRead : ∀ {shape input a rest}, read shape input = some (a, rest) →
      shapeOf a = shape)
    {shapes : List Shape} {input rest : Octets} {entries : List A}
    (h : readMany read shapes input = some (entries, rest)) : entries.map shapeOf = shapes := by
  induction shapes generalizing input rest entries with
  | nil => cases h; rfl
  | cons shape shapes ih =>
    obtain ⟨⟨a, suffix⟩, ha, hRest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨entries, rest⟩, hEntries, hEqual⟩ := Option.bind_eq_some_iff.mp hRest
    cases Option.some.inj hEqual
    simp only [List.map_cons, hRead ha, ih hEntries]

structure PresentationCredential where
  disclosed : List Octets
  bbsProof : Octets
  deriving DecidableEq

structure PresentationPlugin where
  id : Octets
  proof : Octets
  deriving DecidableEq

structure PresentationReadback where
  credentials : List PresentationCredential
  plugins : List PresentationPlugin
  deriving DecidableEq

private def framePresentationCredential (entry : PresentationCredential) : Octets :=
  frameUint 2 entry.disclosed.length ++ entry.disclosed.flatMap (frameVar 4) ++ frameVar 4 entry.bbsProof

private def readPresentationCredential (expectedDisclosures : Nat) (input : Octets) :
    Option (PresentationCredential × Octets) := do
  let (count, rest) ← readUint 2 input
  if count ≠ expectedDisclosures then none else
  let (values, rest) ← readMany (fun (_ : Unit) => readBounded 4 4096) (List.replicate count ()) rest
  let (proof, rest) ← readBounded 4 (2 ^ 14) rest
  pure (⟨values, proof⟩, rest)

private theorem readPresentationCredential_exact {expectedDisclosures : Nat} {input rest : Octets}
    {entry : PresentationCredential} (h : readPresentationCredential expectedDisclosures input = some (entry, rest)) :
    entry.disclosed.length = expectedDisclosures ∧ framePresentationCredential entry ++ rest = input := by
  obtain ⟨⟨count, afterCount⟩, hCount, hNext⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at hNext
  split at hNext
  · cases hNext
  next hExpected =>
    obtain ⟨⟨values, afterValues⟩, hValues, hNext⟩ := Option.bind_eq_some_iff.mp hNext
    obtain ⟨⟨proof, suffix⟩, hProof, hResult⟩ := Option.bind_eq_some_iff.mp hNext
    cases Option.some.inj hResult
    obtain ⟨hLength, hFrame⟩ := readMany_exact (frameVar 4)
      (fun {_ _ _ _} => readBounded_exact) hValues
    simp only [List.length_replicate] at hLength
    refine ⟨hLength.trans (not_ne_iff.mp hExpected), ?_⟩
    simp only [framePresentationCredential, hLength, List.append_assoc]
    rw [readBounded_exact hProof, hFrame, readUint_exact hCount]

private def framePresentationPlugin (entry : PresentationPlugin) : Octets :=
  frameVar 1 entry.id ++ frameVar 4 entry.proof

private def readPresentationPlugin (expectedId : Octets) (input : Octets) :
    Option (PresentationPlugin × Octets) := do
  let (id, rest) ← readBounded 1 64 input
  if id ≠ expectedId then none else
  let (proof, rest) ← readBounded 4 (2 ^ 20) rest
  pure (⟨id, proof⟩, rest)

private theorem readPresentationPlugin_exact {expectedId input rest : Octets} {entry : PresentationPlugin}
    (h : readPresentationPlugin expectedId input = some (entry, rest)) :
    entry.id = expectedId ∧ framePresentationPlugin entry ++ rest = input := by
  obtain ⟨⟨id, afterId⟩, hId, hNext⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at hNext
  split at hNext
  · cases hNext
  next hExpected =>
    obtain ⟨⟨proof, suffix⟩, hProof, hResult⟩ := Option.bind_eq_some_iff.mp hNext
    cases Option.some.inj hResult
    refine ⟨not_ne_iff.mp hExpected, ?_⟩
    rw [framePresentationPlugin, List.append_assoc, readBounded_exact hProof, readBounded_exact hId]

private def presentationMagic : Octets := [66, 67, 68, 80, 1]

/-- Canonical Annex A.7.1.10 serialization of the ordered raw entries. -/
def frameAnnexPresentation (parsed : PresentationReadback) : Octets :=
  presentationMagic ++ frameUint 1 parsed.credentials.length ++
    parsed.credentials.flatMap framePresentationCredential ++ frameUint 1 parsed.plugins.length ++
    parsed.plugins.flatMap framePresentationPlugin

/-- Length of the one-credential framing used by the registered wallet. -/
theorem frameAnnexPresentation_single_length (credential : PresentationCredential) (plugins : List PresentationPlugin) :
    (frameAnnexPresentation ⟨[credential], plugins⟩).length =
      13 + (credential.disclosed.map (fun value => 4 + value.length)).sum + credential.bbsProof.length +
        (plugins.map (fun entry => 5 + entry.id.length + entry.proof.length)).sum := by
  simp only [frameAnnexPresentation, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
    framePresentationCredential, framePresentationPlugin, frameVar, List.length_flatMap, frameUint_length]
  change 5 + 1 + (2 + _ + (4 + credential.bbsProof.length)) + 1 + _ = _
  have hPlugin : (fun a : PresentationPlugin => 1 + a.id.length + (4 + a.proof.length)) =
      (fun a => 5 + a.id.length + a.proof.length) := by
    funext a
    omega
  rw [hPlugin]
  omega

/-- Read the original presentation, checking the framing and the expected
    disclosure counts and plugin identifiers in request order. The selected
    cryptographic proof body is checked by its separate reader. -/
def readAnnexPresentation (disclosures : List Nat) (pluginIds : List Octets) (input : ByteArray) :
    Option PresentationReadback := do
  if input.size > 2 ^ 22 ∨ disclosures.isEmpty ∨ disclosures.length > 8 ∨ pluginIds.length > 16 then none else
  let (magic, rest) ← readFixed 5 (octets input)
  if magic ≠ presentationMagic then none else
  let (credentialCount, rest) ← readUint 1 rest
  if credentialCount ≠ disclosures.length then none else
  let (credentials, rest) ← readMany readPresentationCredential disclosures rest
  let (pluginCount, rest) ← readUint 1 rest
  if pluginCount ≠ pluginIds.length then none else
  let (plugins, rest) ← readMany readPresentationPlugin pluginIds rest
  if rest.isEmpty then some ⟨credentials, plugins⟩ else none

/-- A successful read agrees with the request order and re-encodes to the
    complete original byte sequence. -/
theorem readAnnexPresentation_exact {disclosures : List Nat} {pluginIds : List Octets}
    {input : ByteArray} {parsed : PresentationReadback}
    (h : readAnnexPresentation disclosures pluginIds input = some parsed) :
    parsed.credentials.map (fun entry => entry.disclosed.length) = disclosures ∧
      parsed.plugins.map PresentationPlugin.id = pluginIds ∧
      frameAnnexPresentation parsed = octets input := by
  unfold readAnnexPresentation at h
  split at h
  · cases h
  · obtain ⟨⟨magic, afterMagic⟩, hMagic, hNext⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at hNext
    split at hNext
    · cases hNext
    next hMagicEq =>
      obtain ⟨⟨credentialCount, afterCredentialCount⟩, hCC, hNext⟩ := Option.bind_eq_some_iff.mp hNext
      dsimp only at hNext
      split at hNext
      · cases hNext
      next hCCEq =>
        obtain ⟨⟨credentials, afterCredentials⟩, hCredentials, hNext⟩ := Option.bind_eq_some_iff.mp hNext
        obtain ⟨⟨pluginCount, afterPluginCount⟩, hPC, hNext⟩ := Option.bind_eq_some_iff.mp hNext
        dsimp only at hNext
        split at hNext
        · cases hNext
        next hPCEq =>
          obtain ⟨⟨plugins, suffix⟩, hPlugins, hNext⟩ := Option.bind_eq_some_iff.mp hNext
          dsimp only at hNext
          split at hNext
          next hEmpty =>
            cases Option.some.inj hNext
            have hEmpty : suffix = [] := List.isEmpty_iff.mp hEmpty
            obtain ⟨hLengthC, hFrameC⟩ := readMany_exact framePresentationCredential
              (fun h => (readPresentationCredential_exact h).2) hCredentials
            obtain ⟨hLengthP, hFrameP⟩ := readMany_exact framePresentationPlugin
              (fun h => (readPresentationPlugin_exact h).2) hPlugins
            refine ⟨readMany_shapes _ (fun h => (readPresentationCredential_exact h).1) hCredentials,
              readMany_shapes _ (fun h => (readPresentationPlugin_exact h).1) hPlugins, ?_⟩
            rw [hEmpty, List.append_nil] at hFrameP
            simp only [frameAnnexPresentation, List.append_assoc, hLengthC, hLengthP]
            rw [← not_ne_iff.mp hPCEq, hFrameP, readUint_exact hPC, hFrameC,
              ← not_ne_iff.mp hCCEq, readUint_exact hCC, ← not_ne_iff.mp hMagicEq, (readFixed_exact hMagic).2]
          next => cases hNext

private theorem readFixed_frame (value rest : Octets) :
    readFixed value.length (value ++ rest) = some (value, rest) := by
  simp [readFixed]

private theorem readUint_frame (width n : Nat) (rest : Octets) (h : n < 256 ^ width) :
    readUint width (frameUint width n ++ rest) = some (n, rest) := by
  have hFixed : readFixed width (frameUint width n ++ rest) = some (frameUint width n, rest) := by
    simpa only [frameUint_length] using readFixed_frame (frameUint width n) rest
  simp [readUint, hFixed, unsigned_frameUint width n h]

private theorem readBounded_frame {width maximum : Nat} (value rest : Octets)
    (hMax : maximum < 256 ^ width) (hValue : value.length ≤ maximum) :
    readBounded width maximum (frameVar width value ++ rest) = some (value, rest) := by
  simp [readBounded, frameVar, List.append_assoc, readUint_frame width value.length _ (hValue.trans_lt hMax),
    Nat.not_lt_of_ge hValue, readFixed_frame]

private theorem readMany_frame {A Shape : Type} {read : Shape → Octets → Option (A × Octets)}
    (frame : A → Octets) (shapeOf : A → Shape) (valid : A → Prop)
    (hRead : ∀ a, valid a → ∀ rest, read (shapeOf a) (frame a ++ rest) = some (a, rest))
    (entries : List A) (rest : Octets) (hEntries : ∀ a ∈ entries, valid a) :
    readMany read (entries.map shapeOf) (entries.flatMap frame ++ rest) = some (entries, rest) := by
  induction entries with
  | nil => rfl
  | cons a entries ih =>
    have hHead := hRead a (hEntries a List.mem_cons_self) (entries.flatMap frame ++ rest)
    have hTail := ih (fun b hb => hEntries b (List.mem_cons_of_mem _ hb))
    simp [readMany, List.append_assoc, hHead, hTail]

/-- Width bounds for a raw credential part of the presentation. -/
def PresentationCredential.fitsFrame (credential : PresentationCredential) : Prop :=
  credential.disclosed.length < 65536 ∧
  (∀ value ∈ credential.disclosed, value.length ≤ 4096) ∧ credential.bbsProof.length ≤ 2 ^ 14

/-- Width bounds for a raw plugin part of the presentation. -/
def PresentationPlugin.fitsFrame (plugin : PresentationPlugin) : Prop :=
  plugin.id.length ≤ 64 ∧ plugin.proof.length ≤ 2 ^ 20

private theorem readPresentationCredential_frame (credential : PresentationCredential)
    (h : credential.fitsFrame) (rest : Octets) :
    readPresentationCredential credential.disclosed.length (framePresentationCredential credential ++ rest) =
      some (credential, rest) := by
  have hValues := readMany_frame (read := fun (_ : Unit) => readBounded 4 4096) (frameVar 4) (fun _ : Octets => ()) (fun value => value.length ≤ 4096)
    (fun value hValue suffix => readBounded_frame value suffix (by decide : 4096 < 256 ^ 4) hValue)
    credential.disclosed (frameVar 4 credential.bbsProof ++ rest) h.2.1
  have hShapes : credential.disclosed.map (fun _ => ()) = List.replicate credential.disclosed.length () := by
    induction credential.disclosed with
    | nil => rfl
    | cons head tail ih => simp only [List.map_cons, List.length_cons, List.replicate_succ, ih]
  rw [hShapes] at hValues
  have hProof := readBounded_frame credential.bbsProof rest (by decide : 16384 < 256 ^ 4) h.2.2
  simp [readPresentationCredential, framePresentationCredential, List.append_assoc,
    readUint_frame 2 _ _ h.1, hValues, hProof]

private theorem readPresentationPlugin_frame (plugin : PresentationPlugin) (h : plugin.fitsFrame)
    (rest : Octets) :
    readPresentationPlugin plugin.id (framePresentationPlugin plugin ++ rest) = some (plugin, rest) := by
  have hId := readBounded_frame plugin.id (frameVar 4 plugin.proof ++ rest)
    (by decide : 64 < 256 ^ 1) h.1
  have hProof := readBounded_frame plugin.proof rest (by decide : 1048576 < 256 ^ 4) h.2
  simp [readPresentationPlugin, framePresentationPlugin, List.append_assoc, hId, hProof]

/-- A bounded canonical frame establishes the raw reader premise for the
    independently supplied request shapes. The result retains just the raw
    bytes, before BBS and EPH verification. -/
theorem readAnnexPresentation_frame {disclosures : List Nat} {pluginIds : List Octets}
    {input : ByteArray} {parsed : PresentationReadback}
    (hFrame : frameAnnexPresentation parsed = octets input)
    (hSize : input.size ≤ 2 ^ 22)
    (hCredentialCount : 1 ≤ parsed.credentials.length ∧ parsed.credentials.length ≤ 8)
    (hPluginCount : parsed.plugins.length ≤ 16)
    (hCredentials : ∀ credential ∈ parsed.credentials, credential.fitsFrame)
    (hPlugins : ∀ plugin ∈ parsed.plugins, plugin.fitsFrame)
    (hDisclosures : parsed.credentials.map (fun entry => entry.disclosed.length) = disclosures)
    (hIds : parsed.plugins.map PresentationPlugin.id = pluginIds) :
    readAnnexPresentation disclosures pluginIds input = some parsed := by
  subst disclosures
  subst pluginIds
  have hNonempty : parsed.credentials.isEmpty = false := by
    cases hList : parsed.credentials with
    | nil => simp [hList] at hCredentialCount
    | cons => rfl
  have hCWidth : parsed.credentials.length < 256 ^ 1 := hCredentialCount.2.trans_lt (by decide)
  have hPWidth : parsed.plugins.length < 256 ^ 1 := hPluginCount.trans_lt (by decide)
  let pluginPart := frameUint 1 parsed.plugins.length ++ parsed.plugins.flatMap framePresentationPlugin
  have hMagic (rest : Octets) : readFixed 5 (presentationMagic ++ rest) = some (presentationMagic, rest) := by
    simpa only [show presentationMagic.length = 5 from rfl] using readFixed_frame presentationMagic rest
  have hCs := readMany_frame framePresentationCredential (fun entry => entry.disclosed.length)
    PresentationCredential.fitsFrame readPresentationCredential_frame parsed.credentials pluginPart hCredentials
  have hPs := readMany_frame framePresentationPlugin PresentationPlugin.id
    PresentationPlugin.fitsFrame readPresentationPlugin_frame parsed.plugins [] hPlugins
  rw [List.append_nil] at hPs
  simp [readAnnexPresentation, ← hFrame, frameAnnexPresentation, List.append_assoc, pluginPart, hMagic,
    hNonempty, (show input.size ≤ 4194304 from hSize), Nat.not_lt_of_ge hCredentialCount.2, Nat.not_lt_of_ge hPluginCount,
    readUint_frame _ _ _ hCWidth, hCs, readUint_frame _ _ _ hPWidth, hPs]

private def nonzeroBlsScalar (word : Octets) : Option BLSScalar :=
  let value := unsigned word
  if value = 0 ∨ value ≥ blsOrder then none else some (value : BLSScalar)

/-- All point and scalar words of the selected A.6.2.4.6 proof. The
    commitments' original encoding is also retained for the envelope check. -/
structure BbsProofWords (undisclosed committed : Nat) where
  firstPoints : Fin 3 → BlsG1
  responses : Fin (3 + undisclosed) → BLSScalar
  commitmentBytes : Octets
  commitments : Fin committed → BlsG1
  openingsAndChallenge : Fin (committed + 1) → BLSScalar

/-- Read the selected A.6.2.4.6 proof at the dimensions determined by the
    issuer's message count and the request's disclosed and committed positions. -/
def readBbsProofWords (schemaWidth disclosed committed : Nat) (proof : Octets) :
    Option (BbsProofWords (schemaWidth - disclosed) committed) := do
  let undisclosed := schemaWidth - disclosed
  if disclosed > schemaWidth ∨ committed > undisclosed ∨ schemaWidth > 128 then none else
  let [count, first, responses, commitments, openings] ←
    wireBlocks [8, 144, 32 * (3 + undisclosed), 48 * committed, 32 * (committed + 1)] proof | none
  if unsigned count ≠ committed then none else
  let firstPoints ← readVector (fun word => readBlsG1 false (bytes word)) 48 3 first
  let responseValues ← readVector nonzeroBlsScalar 32 (3 + undisclosed) responses
  let commitmentPoints ← readVector (fun word => readBlsG1 false (bytes word)) 48 committed commitments
  let openingValues ← readVector nonzeroBlsScalar 32 (committed + 1) openings
  pure ⟨firstPoints, responseValues, commitments, commitmentPoints, openingValues⟩

/-- The selected `D` words are preserved even after concrete group decoding. -/
def readBbsCommitmentBytes (schemaWidth disclosed committed : Nat) (proof : Octets) : Option Octets :=
  (readBbsProofWords schemaWidth disclosed committed proof).map BbsProofWords.commitmentBytes

/-- The proof's first points, responses, commitments, opening responses and
    challenge use those exact original blocks in their specified order. -/
theorem readBbsProofWords_exact {schemaWidth disclosed committed : Nat} {proof : Octets}
    {result : BbsProofWords (schemaWidth - disclosed) committed}
    (h : readBbsProofWords schemaWidth disclosed committed proof = some result) :
    let undisclosed := schemaWidth - disclosed
    ∃ (count first responses openings : Octets),
      unsigned count = committed ∧
      wireBlocks [8, 144, 32 * (3 + undisclosed), 48 * committed, 32 * (committed + 1)]
        proof = some [count, first, responses, result.commitmentBytes, openings] ∧
      readVector (fun word => readBlsG1 false (bytes word)) 48 3 first = some result.firstPoints ∧
      readVector nonzeroBlsScalar 32 (3 + undisclosed) responses = some result.responses ∧
      readVector (fun word => readBlsG1 false (bytes word)) 48 committed result.commitmentBytes = some result.commitments ∧
      readVector nonzeroBlsScalar 32 (committed + 1) openings = some result.openingsAndChallenge := by
  unfold readBbsProofWords at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨blocks, hBlocks, hNext⟩ := Option.bind_eq_some_iff.mp h
    split at hNext
    next count first responses d openings =>
      split at hNext
      · cases hNext
      · rename_i hCount
        obtain ⟨_, hFirst, hNext⟩ := Option.bind_eq_some_iff.mp hNext
        obtain ⟨_, hResponses, hNext⟩ := Option.bind_eq_some_iff.mp hNext
        obtain ⟨_, hPoints, hNext⟩ := Option.bind_eq_some_iff.mp hNext
        obtain ⟨_, hOpenings, hResult⟩ := Option.bind_eq_some_iff.mp hNext
        cases Option.some.inj hResult
        exact ⟨count, first, responses, openings, not_ne_iff.mp hCount, hBlocks,
          hFirst, hResponses, hPoints, hOpenings⟩
    next => cases hNext

/-- Canonical compressed encoding of a concrete E1 subgroup point. -/
def serializeG1 (point : BlsG1) : Octets := octets (encodeBlsG1Point point.val)

/-- Ordered canonical E1 words used by the BBS proof and selected credential. -/
def frameBbsPointWords {n : Nat} (points : Fin n → BlsG1) : Octets :=
  (List.ofFn points).flatMap serializeG1

/-- Canonical compressed BLS points occupy 48 octets per point. -/
theorem frameBbsPointWords_length {n : Nat} (points : Fin n → BlsG1) :
    (frameBbsPointWords points).length = n * 48 := by
  unfold frameBbsPointWords
  rw [flatMap_fixedLength serializeG1 (fun point => encodeBlsG1Point_length point.val), List.length_ofFn]

private def frameBbsScalarWords {n : Nat} (scalars : Fin n → BLSScalar) : Octets :=
  (List.ofFn scalars).flatMap (fun x => frameUint 32 x.val)

private theorem readVector_bbsPoints {n : Nat} (points : Fin n → BlsG1)
    (hNonidentity : ∀ i, (points i).val ≠ 0) :
    readVector (fun word => readBlsG1 false (bytes word)) 48 n (frameBbsPointWords points) = some points := by
  refine readVector_frame serializeG1 points (fun i => encodeBlsG1Point_length (points i).val) ?_
  intro i
  change readBlsG1 false (bytes (octets (encodeBlsG1Point (points i).val))) = some (points i)
  rw [bytes_octets]
  exact readBlsG1_encode (points i) (fun _ => hNonidentity i)

private theorem nonzeroBlsScalar_frame (scalar : BLSScalar) (hNonzero : scalar ≠ 0) :
    nonzeroBlsScalar (frameUint 32 scalar.val) = some scalar := by
  have hValue : scalar.val ≠ 0 := fun h =>
    hNonzero (ZMod.val_injective _ (h.trans ZMod.val_zero.symm))
  have hFit : scalar.val < 256 ^ 32 := scalar.val_lt.trans (by decide : blsOrder < 256 ^ 32)
  simp [nonzeroBlsScalar, unsigned_frameUint _ _ hFit, hValue, scalar.val_lt.not_ge]

private theorem readVector_bbsScalars {n : Nat} (scalars : Fin n → BLSScalar)
    (hNonzero : ∀ i, scalars i ≠ 0) :
    readVector nonzeroBlsScalar 32 n (frameBbsScalarWords scalars) = some scalars := by
  unfold frameBbsScalarWords
  exact @readVector_frame BLSScalar nonzeroBlsScalar 32 n (fun scalar => frameUint 32 scalar.val)
    scalars (fun i => frameUint_length 32 (scalars i).val) (fun i => nonzeroBlsScalar_frame (scalars i) (hNonzero i))

/-- The nonzero CD-5 proof words, with commitment octets supplied by the
    ordered canonical encodings of the same commitment points. -/
structure BbsProofWords.Canonical {undisclosed committed : Nat}
    (words : BbsProofWords undisclosed committed) : Prop where
  firstNonidentity : ∀ i, (words.firstPoints i).val ≠ 0
  responseNonzero : ∀ i, words.responses i ≠ 0
  commitmentNonidentity : ∀ i, (words.commitments i).val ≠ 0
  openingNonzero : ∀ i, words.openingsAndChallenge i ≠ 0
  commitmentFrame : words.commitmentBytes = frameBbsPointWords words.commitments

/-- A.6.2.4.5 point and scalar words in proof order. -/
def BbsProofWords.frame {undisclosed committed : Nat} (words : BbsProofWords undisclosed committed) : Octets :=
  frameUint 8 committed ++ frameBbsPointWords words.firstPoints ++ frameBbsScalarWords words.responses ++
    frameBbsPointWords words.commitments ++ frameBbsScalarWords words.openingsAndChallenge

/-- The BBS proof length depends only on the two proof dimensions. -/
theorem BbsProofWords.frame_length {undisclosed committed : Nat} (words : BbsProofWords undisclosed committed) :
    words.frame.length = 280 + 32 * undisclosed + 80 * committed := by
  have hScalarLength {n : Nat} (scalars : Fin n → BLSScalar) : (frameBbsScalarWords scalars).length = n * 32 := by
    unfold frameBbsScalarWords
    rw [flatMap_fixedLength (fun scalar : BLSScalar => frameUint 32 scalar.val)
      (fun scalar => frameUint_length 32 scalar.val), List.length_ofFn]
  simp only [BbsProofWords.frame, List.length_append, frameUint_length, frameBbsPointWords_length, hScalarLength]
  omega

/-- At the independently registered dimensions, the actual CD-5 parser
    recovers all values from their canonical proof bytes. -/
theorem readBbsProofWords_frame {schemaWidth disclosed committed : Nat}
    (words : BbsProofWords (schemaWidth - disclosed) committed)
    (hDisclosed : disclosed ≤ schemaWidth) (hCommitted : committed ≤ schemaWidth - disclosed)
    (hWidth : schemaWidth ≤ 128) (hCanonical : words.Canonical) :
    readBbsProofWords schemaWidth disclosed committed words.frame = some words := by
  have hDimensions : ¬ (disclosed > schemaWidth ∨ committed > schemaWidth - disclosed ∨ schemaWidth > 128) := by
    omega
  have hCount : unsigned (frameUint 8 committed) = committed :=
    unsigned_frameUint 8 committed ((show committed ≤ 128 by omega).trans_lt (by decide))
  let fields := [frameUint 8 committed, frameBbsPointWords words.firstPoints,
    frameBbsScalarWords words.responses, frameBbsPointWords words.commitments,
    frameBbsScalarWords words.openingsAndChallenge]
  have hPointLength {n : Nat} (points : Fin n → BlsG1) : (frameBbsPointWords points).length = n * 48 := by
    unfold frameBbsPointWords
    rw [flatMap_fixedLength serializeG1 (fun point => encodeBlsG1Point_length point.val), List.length_ofFn]
  have hScalarLength {n : Nat} (scalars : Fin n → BLSScalar) : (frameBbsScalarWords scalars).length = n * 32 := by
    unfold frameBbsScalarWords
    rw [flatMap_fixedLength (fun scalar : BLSScalar => frameUint 32 scalar.val)
      (fun scalar => frameUint_length 32 scalar.val), List.length_ofFn]
  have hLengths : fields.map List.length =
      [8, 144, 32 * (3 + (schemaWidth - disclosed)), 48 * committed, 32 * (committed + 1)] := by
    simp only [fields, List.map_cons, List.map_nil, frameUint_length, hPointLength, hScalarLength]
    simp [Nat.mul_comm]
  have hBlocks : wireBlocks [8, 144, 32 * (3 + (schemaWidth - disclosed)), 48 * committed, 32 * (committed + 1)]
      words.frame = some fields := by
    rw [← hLengths]
    simpa [fields, BbsProofWords.frame, List.append_assoc] using wireBlocks_frame fields
  have hFirst := readVector_bbsPoints words.firstPoints hCanonical.firstNonidentity
  have hResponses := readVector_bbsScalars words.responses hCanonical.responseNonzero
  have hCommitments : readVector (fun word => readBlsG1 false (bytes word)) 48 committed
      words.commitmentBytes = some words.commitments := by
    rw [hCanonical.commitmentFrame]
    exact readVector_bbsPoints words.commitments hCanonical.commitmentNonidentity
  have hOpenings := readVector_bbsScalars words.openingsAndChallenge hCanonical.openingNonzero
  simp [readBbsProofWords, hDimensions, hBlocks, fields, hCount, hFirst, hResponses, hCommitments, hOpenings,
    ← hCanonical.commitmentFrame]

/-- The selected commitments occupy precisely the original block between
    the message responses and the opening responses and challenge. -/
theorem readBbsCommitmentBytes_exact {schemaWidth disclosed committed : Nat} {proof commitments : Octets}
    (h : readBbsCommitmentBytes schemaWidth disclosed committed proof = some commitments) :
    ∃ (count first responses openings : Octets) (points : Fin committed → BlsG1),
      unsigned count = committed ∧
      wireBlocks [8, 144, 32 * (3 + (schemaWidth - disclosed)), 48 * committed, 32 * (committed + 1)]
        proof = some [count, first, responses, commitments, openings] ∧
      readVector (fun word => readBlsG1 false (bytes word)) 48 committed commitments = some points := by
  obtain ⟨result, hResult, hBytes⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨count, first, responses, openings, hCount, hBlocks, _, _, hPoints, _⟩ := readBbsProofWords_exact hResult
  exact ⟨count, first, responses, openings, result.commitments, hCount, hBytes ▸ hBlocks, hBytes ▸ hPoints⟩

/-- Values obtained independently from the verifier request and selected
    issuer parameters. Both lists are in presentation order. -/
structure PresentationScope (schemaWidth : Nat) where
  disclosureCounts : List Nat
  pluginIds : List Octets
  context : Octets
  issuerKey : Octets
  issuerSchema : Octets
  disclosureIndexes : List (Fin schemaWidth)

abbrev DisclosureScalarMap (schemaWidth : Nat) := Fin schemaWidth → Octets → Option BLSScalar

private def registeredCommitmentBytes {limbs coreCount L : Nat}
    (request : RegisteredRequest limbs coreCount L) : Octets :=
  (List.ofFn request.layout.indexes).flatMap (fun index => frameUint 2 index.val)

/-- The selected frame agrees with the configured issuer and the original
    presentation, including its canonical BBS words and the signed indices. -/
structure PresentationCredentialMatch {limbs coreCount L : Nat}
    (request : RegisteredRequest limbs coreCount L) (scope : PresentationScope L)
    (disclosureMap : DisclosureScalarMap L) (source : PresentationCredential)
    (selected : SelectedCredential) where
  disclosures : List (Fin L × BLSScalar)
  context : selected.context = scope.context
  issuer : selected.credential.issuerPk = scope.issuerKey
  header : selected.credential.header = frameCredentialHeader L scope.issuerSchema
  committed : selected.credential.core.committed = registeredCommitmentBytes request
  disclosureCount : source.disclosed.length = scope.disclosureIndexes.length
  disclosureMapRead : (scope.disclosureIndexes.zip source.disclosed).mapM
    (fun (index, word) => (fun scalar => (index, scalar)) <$> disclosureMap index word) = some disclosures
  disclosed : readDisclosures L selected.credential.disclosed = some disclosures
  commitments : readBbsCommitmentBytes L source.disclosed.length coreCount source.bbsProof =
    some selected.credential.core.points

private def checkPresentationCredential {limbs coreCount L : Nat}
    (request : RegisteredRequest limbs coreCount L) (scope : PresentationScope L)
    (disclosureMap : DisclosureScalarMap L) (source : PresentationCredential)
    (selected : SelectedCredential) : Option (PresentationCredentialMatch request scope disclosureMap source selected) :=
  if h : selected.context = scope.context ∧ selected.credential.issuerPk = scope.issuerKey ∧
      selected.credential.header = frameCredentialHeader L scope.issuerSchema ∧
      selected.credential.core.committed = registeredCommitmentBytes request ∧
      source.disclosed.length = scope.disclosureIndexes.length ∧
      readBbsCommitmentBytes L source.disclosed.length coreCount source.bbsProof =
        some selected.credential.core.points then
    match hm : (scope.disclosureIndexes.zip source.disclosed).mapM
      (fun (index, word) => (fun scalar => (index, scalar)) <$> disclosureMap index word) with
    | none => none
    | some disclosed =>
      if hd : readDisclosures L selected.credential.disclosed = some disclosed then
        some ⟨disclosed, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hm, hd, h.2.2.2.2.2⟩
      else none
  else none

/-- The concrete device proof retained at the requested credential and
    plugin of the original presentation, under independent verifier inputs. -/
structure RetainedPresentationEPH {limbs coreCount L : Nat} (cfg : TransferConfig)
    (request : RegisteredRequest limbs coreCount L) (nonce : ByteArray) (scope : PresentationScope L)
    (disclosureMap : DisclosureScalarMap L) (envelope : Octets) (input : ByteArray) where
  presentation : PresentationReadback
  credential : PresentationCredential
  plugin : PresentationPlugin
  selected : SelectedCredential
  retained : (outer : EnvelopeReadback) × ConcreteRetainedEPH cfg request nonce outer
  presentationRead : readAnnexPresentation scope.disclosureCounts scope.pluginIds input = some presentation
  credentialAt : presentation.credentials[request.credentialIndex]? = some credential
  pluginAt : presentation.plugins[request.pluginIndex]? = some plugin
  devicePlugin : plugin.id = octets "ecdsa-pop/1".toUTF8
  selectionRead : readSelectedCredential request.credentialIndex envelope = some selected
  credentialMatch : PresentationCredentialMatch request scope disclosureMap credential selected
  retentionRead : retainConcreteAnnexEnvelope cfg request nonce envelope (bytes plugin.proof) = some retained

/-- Select the original BBS proof and EPH proof using the request positions,
    and check the credential frame before handing off to the typed verifier. -/
def retainPresentationEPH {limbs coreCount L : Nat} (cfg : TransferConfig)
    (request : RegisteredRequest limbs coreCount L) (nonce : ByteArray) (scope : PresentationScope L)
    (disclosureMap : DisclosureScalarMap L) (envelope : Octets) (input : ByteArray) :
    Option (RetainedPresentationEPH cfg request nonce scope disclosureMap envelope input) :=
  match hp : readAnnexPresentation scope.disclosureCounts scope.pluginIds input with
  | none => none
  | some presentation =>
    match hc : presentation.credentials[request.credentialIndex]? with
    | none => none
    | some credential =>
      match ha : presentation.plugins[request.pluginIndex]? with
      | none => none
      | some plugin =>
        if hi : plugin.id = octets "ecdsa-pop/1".toUTF8 then
          match hs : readSelectedCredential request.credentialIndex envelope with
          | none => none
          | some selected =>
            match checkPresentationCredential request scope disclosureMap credential selected with
            | none => none
            | some linked =>
              match hr : retainConcreteAnnexEnvelope cfg request nonce envelope (bytes plugin.proof) with
              | none => none
              | some retained => some ⟨presentation, credential, plugin, selected, retained,
                  hp, hc, ha, hi, hs, linked, hr⟩
        else none

private theorem PresentationCredentialMatch.read {limbs coreCount L : Nat}
    {request : RegisteredRequest limbs coreCount L} {scope : PresentationScope L}
    {disclosureMap : DisclosureScalarMap L} {source : PresentationCredential}
    {selected : SelectedCredential}
    (matched : PresentationCredentialMatch request scope disclosureMap source selected) :
    checkPresentationCredential request scope disclosureMap source selected = some matched := by
  unfold checkPresentationCredential
  split
  next hMatch =>
    split
    next hNone => rw [matched.disclosureMapRead] at hNone; cases hNone
    next values hSome =>
      have hSame := Option.some.inj (hSome.symm.trans matched.disclosureMapRead)
      subst values
      split
      next h => cases matched; rfl
      next h => exact (h matched.disclosed).elim
  next hMatch =>
    exact (hMatch ⟨matched.context, matched.issuer, matched.header, matched.committed,
      matched.disclosureCount, matched.commitments⟩).elim

/-- The selected byte reader combines exactly these individually checked
    presentation, credential, and EPH inputs. -/
theorem RetainedPresentationEPH.read {limbs coreCount L : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L} {nonce input : ByteArray} {scope : PresentationScope L}
    {disclosureMap : DisclosureScalarMap L} {envelope : Octets}
    (retained : RetainedPresentationEPH cfg request nonce scope disclosureMap envelope input) :
    retainPresentationEPH cfg request nonce scope disclosureMap envelope input = some retained := by
  unfold retainPresentationEPH
  split
  next hNone => rw [retained.presentationRead] at hNone; cases hNone
  next presentation hp =>
    have hPresentation := Option.some.inj (hp.symm.trans retained.presentationRead)
    subst presentation
    split
    next hNone => rw [retained.credentialAt] at hNone; cases hNone
    next credential hc =>
      have hCredential := Option.some.inj (hc.symm.trans retained.credentialAt)
      subst credential
      split
      next hNone => rw [retained.pluginAt] at hNone; cases hNone
      next plugin ha =>
        have hPlugin := Option.some.inj (ha.symm.trans retained.pluginAt)
        subst plugin
        split
        next hi =>
          split
          next hNone => rw [retained.selectionRead] at hNone; cases hNone
          next selected hs =>
            have hSelected := Option.some.inj (hs.symm.trans retained.selectionRead)
            subst selected
            split
            next hNone => rw [retained.credentialMatch.read] at hNone; cases hNone
            next linked hm =>
              have hLinked := Option.some.inj (hm.symm.trans retained.credentialMatch.read)
              subst linked
              split
              next hNone => rw [retained.retentionRead] at hNone; cases hNone
              next ep hr =>
                have hEph := Option.some.inj (hr.symm.trans retained.retentionRead)
                subst ep
                cases retained
                rfl
        next hi => exact (hi retained.devicePlugin).elim

/-- Original full presentation, selected credential fields, registered
    commitment positions, and the proof used by typed EPH retention agree. -/
theorem RetainedPresentationEPH.original {limbs coreCount L : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L} {nonce input : ByteArray} {scope : PresentationScope L}
    {disclosureMap : DisclosureScalarMap L} {envelope : Octets}
    (r : RetainedPresentationEPH cfg request nonce scope disclosureMap envelope input) :
    frameAnnexPresentation r.presentation = octets input ∧
      r.selected.credential.issuerPk = scope.issuerKey ∧
      r.selected.credential.core.committed = (List.ofFn request.layout.indexes).flatMap
        (fun index => frameUint 2 index.val) ∧
      readBbsCommitmentBytes L r.credential.disclosed.length coreCount r.credential.bbsProof =
        some r.selected.credential.core.points ∧
      r.retained.2.wire.proof = bytes r.plugin.proof :=
  ⟨(readAnnexPresentation_exact r.presentationRead).2.2, r.credentialMatch.issuer,
    r.credentialMatch.committed, r.credentialMatch.commitments,
    (retainConcreteAnnexEnvelope_original r.retentionRead).2.2⟩

/-- At the bound presentation, the native device port takes the original EPH
    proof and the native BBS port uses the original ordered commitments and
    the request's original signed positions. The key is decoded from the
    independently supplied issuer bytes checked against that selected frame. -/
theorem WirePorts.verifierReadsPresentation {limbs coreCount L : Nat} {Out : Type}
    {I : Issuer BLSScalar BlsG1 L} {pg : PedGens BlsG1} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L} {nonce input : ByteArray} {scope : PresentationScope L}
    {disclosureMap : DisclosureScalarMap L} {envelope : Octets}
    (r : RetainedPresentationEPH cfg request nonce scope disclosureMap envelope input)
    (p : ConcreteWirePorts I pg cfg request nonce Out) (o : Out)
    (hStatement : p.statement ((p.scalar 0).statement o) = r.retained.2.statement)
    (hProof : (p.wire o).proof = r.retained.2.wire.proof) :
    let v := p.retained.verifier
    let s := (v.scalar 0).statement o
    (p.wire o).proof = bytes r.plugin.proof ∧
      readBlsIssuerKey (bytes scope.issuerKey) = some r.retained.2.issuer ∧
      v.core.committedIndexes s = List.ofFn request.layout.indexes ∧
      readBbsCommitmentBytes L r.credential.disclosed.length coreCount r.credential.bbsProof =
        some ((v.core.commitments s).flatMap (fun point => octets (encodeBlsG1Point point.val))) := by
  obtain ⟨hEPH, selected, hSelected, hKey, _, hD⟩ :=
    p.verifierReadsConcreteEnvelope o r.retentionRead hStatement hProof
  have hSame : selected = r.selected := Option.some.inj (hSelected.symm.trans r.selectionRead)
  subst selected
  refine ⟨hEPH, ?_, ?_, r.credentialMatch.commitments.trans (congrArg some hD.symm)⟩
  · rwa [← r.credentialMatch.issuer]
  · let parsed := parsedStatement request nonce (readBlsG1 true) readTomCompressed
      (readBindingTail readP256Compressed (readBlsG1 true) readTomCompressed)
      (p.statement ((p.scalar 0).statement o))
    exact congrArg List.ofFn parsed.indexMatch

/-- The selected original presentation's concrete issuer is the same point
    as the native BBS port's scope-checked public key. -/
theorem WirePorts.presentation_issuerPoint {limbs coreCount L : Nat} {Out : Type}
    {I : Issuer BLSScalar BlsG1 L} {pg : PedGens BlsG1} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L} {nonce input : ByteArray} {scope : PresentationScope L}
    {disclosureMap : DisclosureScalarMap L} {envelope : Octets}
    (r : RetainedPresentationEPH cfg request nonce scope disclosureMap envelope input)
    (p : ConcreteWirePorts I pg cfg request nonce Out) (o : Out) (issuerPoint : I.PK → BlsG2)
    (hStatement : p.statement ((p.scalar 0).statement o) = r.retained.2.statement)
    (hAccept : (p.withCredentialScope (bytes scope.context)
      (fun key => encodeBlsG2Point (issuerPoint key).val)).acceptable o = true) :
    r.retained.2.issuer = issuerPoint (p.bbs.pk ((p.scalar 0).statement o)) :=
  p.credentialScope_issuerPoint o issuerPoint (hStatement ▸ r.retained.2.issuerRead) hAccept

end DeviceBinding.AcceptedTranscript
