-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import OriginalSourceSelection

/-! # Select the registered source row directly from a full envelope read -/

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves

open AcceptedTranscript Socket

set_option exponentiation.threshold 1024

-- The presentation reader keeps its byte and list readers private. The
-- local byte expressions below match the corresponding reads by definitional
-- equality. The list argument is the actual reader with its two equations.
private def block (width : Nat) (input : Octets) : Option (Octets × Octets) :=
  if width ≤ input.length then some (input.take width, input.drop width) else none

private theorem block_length {width : Nat} {input value rest : Octets}
    (read : block width input = some (value, rest)) : value.length = width := by
  unfold block at read
  split at read
  · rename_i fits
    cases read
    simp [Nat.min_eq_left fits]
  · contradiction

private def word (width : Nat) (input : Octets) : Option (Nat × Octets) := do
  let (value, rest) ← block width input
  pure (unsigned value, rest)

private theorem unsigned_bound (value : Octets) : unsigned value < 256 ^ value.length := by
  induction value using List.reverseRecOn with
  | nil => decide
  | append_singleton init b ih =>
    have hb := UInt8.toNat_lt b
    simp only [List.length_append, List.length_singleton, pow_succ, unsigned,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    change 256 * unsigned init + b.toNat < 256 ^ init.length * 256
    omega

private theorem word_bound {width n : Nat} {input rest : Octets}
    (read : word width input = some (n, rest)) : n < 256 ^ width := by
  obtain ⟨⟨value, _⟩, got, eq⟩ := Option.bind_eq_some_iff.mp read
  cases Option.some.inj eq
  rw [← block_length got]
  exact unsigned_bound value

private def bounded (width limit : Nat) (input : Octets) : Option (Octets × Octets) := do
  let (n, rest) ← word width input
  if limit < n then none else block n rest

private theorem bounded_length (width limit : Nat) (input : Octets) {value rest : Octets}
    (read : bounded width limit input = some (value, rest)) : value.length ≤ limit := by
  obtain ⟨⟨n, _⟩, _, got⟩ := Option.bind_eq_some_iff.mp read
  dsimp only at got
  split at got
  · contradiction
  · rw [block_length got]
    omega

private theorem batch_bounds {S A : Type}
    {batch : (S → Octets → Option (A × Octets)) → List S → Octets → Option (List A × Octets)}
    {one : S → Octets → Option (A × Octets)} {shapes : List S} {input rest : Octets} {rows : List A}
    (read : batch one shapes input = some (rows, rest)) (valid : A → Prop)
    (nil : ∀ bs, batch one [] bs = some ([], bs))
    (cons : ∀ s ss bs, batch one (s :: ss) bs = (do
      let (x, bs) ← one s bs
      let (xs, bs) ← batch one ss bs
      pure (x :: xs, bs)))
    (check : ∀ s bs x tail, one s bs = some (x, tail) → valid x) :
    rows.length = shapes.length ∧ ∀ x ∈ rows, valid x := by
  induction shapes generalizing input rows with
  | nil =>
    rw [nil] at read
    cases read
    simp
  | cons s ss ih =>
    rw [cons] at read
    obtain ⟨⟨x, suffix⟩, head, read⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨⟨xs, _⟩, tail, out⟩ := Option.bind_eq_some_iff.mp read
    cases Option.some.inj out
    obtain ⟨length, members⟩ := ih tail
    exact ⟨by simp [length], List.forall_mem_cons.mpr ⟨check _ _ _ _ head, members⟩⟩

private theorem frame_bounds {counts : List Nat} {plugins : List Octets} {input : ByteArray}
    {parsed : PresentationReadback} (read : readAnnexPresentation counts plugins input = some parsed) :
    input.size ≤ 2 ^ 22 ∧ (1 ≤ parsed.credentials.length ∧ parsed.credentials.length ≤ 8) ∧
      parsed.plugins.length ≤ 16 ∧ (∀ c ∈ parsed.credentials, c.fitsFrame) ∧
      (∀ p ∈ parsed.plugins, p.fitsFrame) := by
  obtain ⟨countsEq, idsEq, _⟩ := readAnnexPresentation_exact read
  have nc := congrArg List.length countsEq
  have np := congrArg List.length idsEq
  simp only [List.length_map] at nc np
  unfold readAnnexPresentation at read
  split at read
  · contradiction
  rename_i checked
  have pos : 0 < counts.length := List.length_pos_iff.mpr fun eq => checked (Or.inr (Or.inl (by simp [eq])))
  refine ⟨by omega, by omega, by omega, ?_⟩
  obtain ⟨⟨_, _⟩, _, read⟩ := Option.bind_eq_some_iff.mp read
  dsimp only at read
  split at read
  · contradiction
  obtain ⟨⟨_, _⟩, _, read⟩ := Option.bind_eq_some_iff.mp read
  dsimp only at read
  split at read
  · contradiction
  obtain ⟨⟨cs, _⟩, hc, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨⟨_, _⟩, _, read⟩ := Option.bind_eq_some_iff.mp read
  dsimp only at read
  split at read
  · contradiction
  obtain ⟨⟨ps, _⟩, hp, read⟩ := Option.bind_eq_some_iff.mp read
  dsimp only at read
  split at read
  case isFalse => contradiction
  cases Option.some.inj read
  constructor
  · refine (batch_bounds hc PresentationCredential.fitsFrame (fun _ => rfl) (fun _ _ _ => rfl) ?_).2
    intro expected bs entry suffix got
    obtain ⟨⟨n, rest⟩, count, got⟩ := Option.bind_eq_some_iff.mp got
    dsimp only at got
    split at got
    · contradiction
    obtain ⟨⟨values, more⟩, valuesRead, got⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨⟨proof, _⟩, proofRead, got⟩ := Option.bind_eq_some_iff.mp got
    cases Option.some.inj got
    obtain ⟨len, fit⟩ := batch_bounds valuesRead (fun v => v.length ≤ 4096) (fun _ => rfl)
      (fun _ _ _ => rfl) (fun _ input _ _ => bounded_length 4 4096 input)
    rw [List.length_replicate] at len
    have small : n < 65536 := word_bound (width := 2) (input := bs) count
    exact ⟨len.trans_lt small, fit, bounded_length 4 (2 ^ 14) more proofRead⟩
  · refine (batch_bounds hp PresentationPlugin.fitsFrame (fun _ => rfl) (fun _ _ _ => rfl) ?_).2
    intro expected bs entry suffix got
    obtain ⟨⟨id, rest⟩, idRead, got⟩ := Option.bind_eq_some_iff.mp got
    dsimp only at got
    split at got
    · contradiction
    obtain ⟨⟨proof, _⟩, proofRead, got⟩ := Option.bind_eq_some_iff.mp got
    cases Option.some.inj got
    exact ⟨bounded_length 1 64 bs idRead, bounded_length 4 (2 ^ 20) rest proofRead⟩

/-- The envelope builder already decoded the entire CD5 proof to obtain
the commitment block. Recover those same words, including their dimensions
and canonical encoding, together with the builder's ordered disclosures. -/
private theorem canonical_row {cfg : FullEnvelopeCredentialConfig} {entry : PresentationCredential}
    {values : List Nat} {row : CredentialReadback}
    (origin : FullEnvelopeCredentialOrigin cfg entry values row) :
    ∃ src : CanonicalEnvelopeCredential cfg entry values,
      src.frameFields = row ∧ (frameCredential row).length < 256 ^ 4 := by
  obtain ⟨pairs, indices, mapped, ordered, encoded, _⟩ := origin.disclosed
  obtain ⟨words, read, points⟩ := Option.map_eq_some_iff.mp origin.originalCommitments
  obtain ⟨canonical, frame⟩ := readBbsProofWords_canonical read
  have dims : entry.disclosed.length ≤ cfg.schemaWidth ∧
      cfg.committedIndexes.length ≤ cfg.schemaWidth - entry.disclosed.length := by
    unfold readBbsProofWords at read
    dsimp only at read
    split at read
    · contradiction
    · omega
  let src : CanonicalEnvelopeCredential cfg entry values :=
    ⟨origin.configured, origin.disclosureCount, pairs, indices, mapped, ordered,
      dims.1, dims.2, words, frame.symm, canonical⟩
  refine ⟨src, ?_, origin.frameSize⟩
  change (⟨cfg.issuerKey, frameCredentialHeader cfg.schemaWidth cfg.issuerSchema, frameDisclosures pairs,
    ⟨cfg.schemaWidth, cfg.committedIndexes.flatMap (frameUint 2), words.commitmentBytes⟩⟩ : CredentialReadback) = row
  rw [← origin.issuer, ← origin.header, ← encoded, points, ← origin.width, ← origin.committed]

/-- Recover all source rows, with every frame-size guard, directly from
the successful envelope read on the original presentation and mapped rows. -/
theorem rows_of_build {context : Octets} {configs : List FullEnvelopeCredentialConfig}
    {plugins : List Octets} {input : ByteArray} {mapped : List (List Nat)} {envelope : Octets}
    (built : buildFullEnvelope context configs plugins input mapped = some envelope) :
    Nonempty (AcceptedFullSourceRows context configs plugins input mapped) := by
  have contextBound : context.length < 256 ^ 4 := by
    unfold buildFullEnvelope at built
    split at built
    · contradiction
    · omega
  obtain ⟨parsed, rows, read, reframe, counts, ids, _, nrows, _, nmapped, _, _, origin⟩ :=
    buildFullEnvelope_readback built
  obtain ⟨size, credentials, plugins, hcreds, hplugins⟩ := frame_bounds read
  refine ⟨⟨parsed, rows, contextBound, reframe, size, credentials, plugins, hcreds,
    hplugins, counts, ids, nmapped.symm.trans nrows, nrows, ?_⟩⟩
  intro i config credential values row hc hd hv hr
  exact canonical_row (origin i config credential values row hc hd hv hr).1

variable {limbs coreCount L : Nat} {base : BbsEphRequest limbs coreCount L}
variable {template : AnnexPresentationRequest} {Nonce K PairingTarget : Type}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget]
variable (family : ConfiguredRawFamily base template Nonce K PairingTarget) (n : Nonce)
variable {configs : List FullEnvelopeCredentialConfig} {raw : DecoratedWire}

/-- The registered index exists in both the presentation and mapped list
because the full reader aligns both lengths with the configuration. -/
theorem selection_of_rows (scope : FullEnvelopeRegisteredScope base configs)
    (source : AcceptedFullSourceRows base.scope.context configs base.scope.pluginIds raw.1 raw.2) :
    Nonempty (family.OriginalSourceSelection configs n raw) := by
  have index : base.layout.credentialIndex < configs.length := by
    by_contra absent
    have selected := scope.selectedAt
    rw [List.getElem?_eq_none (Nat.le_of_not_gt absent)] at selected
    cases selected
  have counts := congrArg List.length source.disclosureCounts
  simp only [List.length_map] at counts
  have atCredential : base.layout.credentialIndex < source.presentation.credentials.length := counts ▸ index
  have atValues : base.layout.credentialIndex < raw.2.length := source.mappedCount ▸ index
  exact ⟨⟨source, _, _, List.getElem?_eq_getElem atCredential, List.getElem?_eq_getElem atValues⟩⟩

/-- No manual selected credential, scalar list or canonical row witness
is required once the complete decorated input builds the envelope. -/
theorem selection_of_build (scope : FullEnvelopeRegisteredScope base configs) {envelope : Octets}
    (built : buildFullEnvelope base.scope.context configs base.scope.pluginIds raw.1 raw.2 = some envelope) :
    Nonempty (family.OriginalSourceSelection configs n raw) := by
  obtain ⟨source⟩ := rows_of_build built
  exact selection_of_rows family n scope source

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves.rows_of_build
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves.selection_of_rows
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves.selection_of_build
