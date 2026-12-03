-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.AcceptedBbsEphPort

namespace DeviceBinding.AcceptedTranscript

/-!
The concrete canonical device codec has no statement at an unframeable
plugin selector or public nonce. The Lean registration record stores the
selector as a natural number, and the nonce family takes an injective encoder
without bounding its output length. A.7.1 has at most 16 plugins and a
16-to-64-octet public nonce. Applying those profile bounds here requires the
correspondence with the validated request.
-/

private theorem fixedUnsignedBound (word : Octets) : unsigned word < 256 ^ word.length := by
  induction word using List.reverseRecOn with
  | nil => decide
  | append_singleton init b ih =>
      have hByte : b.toNat < 256 := UInt8.toNat_lt b
      simp only [List.length_append, List.length_singleton, pow_succ, unsigned,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      change 256 * unsigned init + b.toNat < 256 ^ init.length * 256
      omega

/-- Both same-request fields retained by the device codec have concrete octet limits. -/
theorem deviceMessage_scopeWidths {msg : ByteArray} {m : MessageFields}
    (h : readMessageFields msg = some m) :
    m.pluginIndex < 256 ^ 2 ∧ m.nonce.length < 256 ^ 4 := by
  unfold readMessageFields at h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨nonce, _⟩, hNonce, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h
  next =>
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨indexWord, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨index, hIndex, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    constructor
    · change (if indexWord.length = 2 then some (unsigned indexWord) else none) = some index at hIndex
      split at hIndex
      next hw =>
        cases Option.some.inj hIndex
        simpa [hw] using fixedUnsignedBound indexWord
      next => cases hIndex
    · obtain ⟨_, _, hNonce⟩ := Option.bind_eq_some_iff.mp hNonce
      obtain ⟨⟨size, rest⟩, hSize, hNonce⟩ := Option.bind_eq_some_iff.mp hNonce
      obtain ⟨⟨sizeWord, _⟩, hSizeWord, hSize⟩ := Option.bind_eq_some_iff.mp hSize
      have hSizeBound : size < 256 ^ 4 := by
        have hSizeEq : unsigned sizeWord = size := congrArg Prod.fst (Option.some.inj hSize)
        rw [← hSizeEq]
        change (if 4 ≤ _ then some (_, _) else none) = some (sizeWord, _) at hSizeWord
        split at hSizeWord
        next hWidth =>
          have hWord := congrArg Prod.fst (Option.some.inj hSizeWord)
          change List.take 4 _ = sizeWord at hWord
          rw [← hWord]
          apply lt_of_lt_of_eq (fixedUnsignedBound _)
          rw [List.length_take, min_eq_left hWidth]
        next => cases hSizeWord
      change (if size ≤ rest.length then some (rest.take size, rest.drop size) else none) = _ at hNonce
      split at hNonce
      next hLen =>
        have hTake : rest.take size = nonce := congrArg Prod.fst (Option.some.inj hNonce)
        rwa [← hTake, List.length_take, min_eq_left hLen]
      next => cases hNonce

/-- Merely possessing a registered request and arbitrary independently encoded nonce
    cannot supply a fallback statement for the existing concrete codec. -/
theorem concreteBindingCodec_statementWidths {limbs reps coreCount L : Nat}
    (request : RegisteredRequest limbs coreCount L) (nonce : ByteArray)
    (s : (concreteBindingCodec (reps := reps) request nonce).Stmt) :
    request.pluginIndex < 256 ^ 2 ∧ nonce.size < 256 ^ 4 := by
  let c := concreteBindingCodec (reps := reps) request nonce
  obtain ⟨parsed, hp, hd⟩ := retainedStatement request nonce (readBlsG1 true) readTomCompressed
    (readBindingTail readP256Compressed (readBlsG1 true) readTomCompressed) s
  obtain ⟨hf, _, _⟩ := readParsedMessage_provenance hp
  obtain ⟨hpwidth, hnwidth⟩ := deviceMessage_scopeWidths hf
  have hm := c.stmt_matches s
  change _ ∧ (DeviceBinding.DeviceCanonicalCodecs.Stmt.decoded c s).pluginIndex = request.pluginIndex ∧
    _ ∧ _ ∧ (DeviceBinding.DeviceCanonicalCodecs.Stmt.decoded c s).nonce = nonce at hm
  change DeviceBinding.DeviceCanonicalCodecs.Stmt.decoded c s = parsed.deviceMessage at hd
  rw [hd] at hm
  have hPlugin : parsed.fields.pluginIndex = request.pluginIndex := hm.2.1
  have hNonce : (bytes parsed.fields.nonce).size = nonce.size := congrArg ByteArray.size hm.2.2.2.2
  rw [← hPlugin, ← hNonce]
  exact ⟨hpwidth, by simpa [bytes, ByteArray.size] using hnwidth⟩

theorem concreteBindingCodec_noDefaultAtUnframeablePlugin {limbs reps coreCount L : Nat}
    (request : RegisteredRequest limbs coreCount L) (nonce : ByteArray)
    (invalid : 256 ^ 2 ≤ request.pluginIndex) :
    IsEmpty (concreteBindingCodec (reps := reps) request nonce).Stmt :=
  ⟨fun s => Nat.not_lt_of_ge invalid (concreteBindingCodec_statementWidths request nonce s).1⟩

theorem concreteBindingCodec_noDefaultAtUnframeableNonce {limbs reps coreCount L : Nat}
    (request : RegisteredRequest limbs coreCount L) (nonce : ByteArray)
    (invalid : 256 ^ 4 ≤ nonce.size) :
    IsEmpty (concreteBindingCodec (reps := reps) request nonce).Stmt :=
  ⟨fun s => Nat.not_lt_of_ge invalid (concreteBindingCodec_statementWidths request nonce s).2⟩

/-- A total common-output port is impossible as soon as one request in the
    family has either out-of-range field and the common output is inhabited. -/
theorem concreteBindingCodec_commonOutputWidths {limbs reps coreCount L : Nat} {Raw : Type}
    [Nonempty Raw] (request : RegisteredRequest limbs coreCount L) (nonce : ByteArray)
    (device : CanonicalDevicePort (concreteBindingCodec (reps := reps) request nonce) Raw) :
    request.pluginIndex < 256 ^ 2 ∧ nonce.size < 256 ^ 4 :=
  concreteBindingCodec_statementWidths request nonce (device.statement (Classical.choice ‹Nonempty Raw›))

end DeviceBinding.AcceptedTranscript
