-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningFacts
import VCVio.OracleComp.Constructions.SampleableType.Measure

namespace DeviceBinding.Signing

open OracleComp OracleSpec ENNReal

variable {F P Msg : Type} [Field F] [AddCommGroup P] [Module F P]

/-- At fixed key and message, a signing nonce giving a specified signature up to sign
has one of two explicitly determined values. -/
theorem signedNonce_candidates (xModOrder : P → F) (G : P) (d h nonce : F)
    (target : Signature F) (hn : nonce ≠ 0) (hs : target.2 ≠ 0)
    (heq : UpToSign (signatureFromNonce xModOrder G d h nonce) target) :
    nonce = (h + target.1 * d) / target.2 ∨
      nonce = (h + target.1 * d) / (-target.2) := by
  have he := signatureFromNonce_mul xModOrder G d h nonce hn
  rw [heq.1] at he
  rcases heq.2 with he₂ | he₂
  · rw [he₂] at he
    exact Or.inl ((eq_div_iff hs).mpr (by simpa only [mul_comm nonce] using he))
  · rw [he₂] at he
    exact Or.inr ((eq_div_iff (neg_ne_zero.mpr hs)).mpr (by simpa only [mul_comm nonce] using he))

variable [Fintype F]

open Classical in
/-- At most two usable nonces can repeat a designated signature modulo reflection. -/
theorem usableNonce_collision_card (xModOrder : P → F) (G : P) (d h : F)
    (target : Signature F) (hs : target.2 ≠ 0) :
    (Finset.univ.filter fun nonce : ↥(usableNonces xModOrder G d h) =>
      UpToSign (signatureFromNonce xModOrder G d h nonce.val) target).card ≤ 2 := by
  let U := usableNonces xModOrder G d h
  let colliding : Finset ↥U := Finset.univ.filter fun nonce =>
    UpToSign (signatureFromNonce xModOrder G d h nonce.val) target
  let a := (h + target.1 * d) / target.2
  let b := (h + target.1 * d) / (-target.2)
  let candidates : Finset F := {a, b}
  have hm : Set.MapsTo (Subtype.val : ↥U → F) (↑colliding) (↑candidates) := by
    intro nonce hm
    have hu : NonceUsable xModOrder G d h nonce.val := by
      simpa only [U, usableNonces, Finset.mem_filter, Finset.mem_univ, true_and] using nonce.property
    have he := (Finset.mem_filter.mp (show nonce ∈ colliding from hm)).2
    simpa only [candidates, a, b, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] using
      signedNonce_candidates xModOrder G d h nonce.val target hu.1 hs he
  have hc : colliding.card ≤ candidates.card :=
    Finset.card_le_card_of_injOn Subtype.val hm Subtype.val_injective.injOn
  exact hc.trans (by simpa only [candidates, Finset.card_singleton] using
    Finset.card_insert_le a ({b} : Finset F))

open Classical in
/-- The probability that a fresh randomized signing call repeats a designated signature
modulo sign is at most two divided by its count of usable nonces. -/
theorem randomizedSign_collision_le (xModOrder : P → F) (G : P) (d h : F)
    (target : Signature F) (hs : target.2 ≠ 0) :
    Pr{let reply ← (randomizedSign xModOrder G d h)}[
      ∃ signature, reply = some signature ∧ UpToSign signature target] ≤
      2 / (Fintype.card ↥(usableNonces xModOrder G d h) : ℝ≥0∞) := by
  unfold randomizedSign
  split
  · rename_i hU
    let _ := SampleableType.finsetCoe _ hU
    simp only [prEvent_norm, Option.some.injEq, exists_eq_left', SampleableType.prEvent_uniformSample]
    exact ENNReal.div_le_div_right (by exact_mod_cast usableNonce_collision_card xModOrder G d h target hs) _
  · simp

omit [Fintype F] in
/-- After an original-fresh run, only a new log entry can remove freshness. -/
theorem not_fresh_append_iff (original additional : Log F Msg) (message : Msg)
    (signature : Signature F) (h : Fresh original message signature) :
    ¬ Fresh (original ++ additional) message signature ↔
      ∃ entry ∈ additional, entry.1 = message ∧ UpToSign entry.2 signature := by
  classical
  rw [Fresh, not_not]
  constructor
  · rintro ⟨entry, hm, he⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact (h ⟨entry, hm, he⟩).elim
    · exact ⟨entry, hm, he⟩
  · rintro ⟨entry, hm, he⟩
    exact ⟨entry, List.mem_append_right _ hm, he⟩

end DeviceBinding.Signing
