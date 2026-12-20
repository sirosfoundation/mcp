-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SigningGame


namespace DeviceBinding.Signing

variable {F P Msg : Type} [Field F] [AddCommGroup P] [Module F P]

omit [AddCommGroup P] [Module F P] in
theorem upToSign_refl (a : Signature F) : UpToSign a a := ⟨rfl, Or.inl rfl⟩

omit [AddCommGroup P] [Module F P] in
theorem upToSign_symm {a b : Signature F} (h : UpToSign a b) : UpToSign b a := by
  refine ⟨h.1.symm, h.2.elim (fun hs => Or.inl hs.symm) fun hs => Or.inr ?_⟩
  rw [hs, neg_neg]

omit [AddCommGroup P] [Module F P] in
theorem upToSign_trans {a b c : Signature F} (h₁ : UpToSign a b) (h₂ : UpToSign b c) :
    UpToSign a c := by
  refine ⟨h₁.1.trans h₂.1, ?_⟩
  rcases h₁.2 with hs | hs
  · rw [hs]
    exact h₂.2
  · rcases h₂.2 with ht | ht
    · exact Or.inr (hs.trans (congrArg Neg.neg ht))
    · exact Or.inl (by rw [hs, ht, neg_neg])

/-- The nonce relation checked by honest randomized signing. -/
theorem signatureFromNonce_mul (xModOrder : P → F) (G : P) (d h nonce : F) (hn : nonce ≠ 0) :
    (signatureFromNonce xModOrder G d h nonce).2 * nonce =
      h + (signatureFromNonce xModOrder G d h nonce).1 * d := by
  unfold signatureFromNonce
  exact div_mul_cancel₀ _ hn

/-- An honest signature reconstructs the exact nonce point. -/
theorem signatureFromNonce_point (xModOrder : P → F) (G : P) (d h nonce : F)
    (hu : NonceUsable xModOrder G d h nonce) :
    verificationPoint G (d • G) h (signatureFromNonce xModOrder G d h nonce) = nonce • G := by
  let signature := signatureFromNonce xModOrder G d h nonce
  have hc : (h / signature.2 + signature.1 / signature.2 * d) = nonce := by
    calc
      _ = (h + signature.1 * d) / signature.2 := by ring
      _ = nonce := (div_eq_iff hu.2.2.2).mpr
        (by simpa only [mul_comm nonce] using (signatureFromNonce_mul xModOrder G d h nonce hu.1).symm)
  unfold verificationPoint
  rw [smul_smul, ← add_smul, hc]

/-- Every usable nonce yields a valid signature for the enrolled public key. -/
theorem signatureFromNonce_valid (xModOrder : P → F) (G : P) (d h nonce : F)
    (hu : NonceUsable xModOrder G d h nonce) :
    let signature := signatureFromNonce xModOrder G d h nonce
    SignatureValid xModOrder G (d • G) h signature.1 signature.2 := by
  let signature := signatureFromNonce xModOrder G d h nonce
  have hp := signatureFromNonce_point xModOrder G d h nonce hu
  refine ⟨hu.2.2.1, hu.2.2.2, ?_, ?_⟩
  · change verificationPoint G (d • G) h signature ≠ 0
    rw [hp]
    exact hu.2.1
  · change xModOrder (verificationPoint G (d • G) h signature) = signature.1
    rw [hp]
    rfl

/-- Reflecting the signature scalar also reflects the exact reconstructed point. -/
theorem verificationPoint_reflect (G Q : P) (h r s : F) :
    verificationPoint G Q h (r, -s) = -verificationPoint G Q h (r, s) := by
  simp [verificationPoint, div_neg, neg_smul, add_comm]

/-- The group equations yielded by two SM executions bind the exact presented K. -/
theorem claimWin_of_recovery (xModOrder : P → F) (G Q K W : P) (hash : Msg → F)
    (message : Msg) (log : Log F Msg) {alpha₀ alpha₁ : F}
    (hK : K ≠ 0) (hW : W ≠ 0) (hr : xModOrder K ≠ 0)
    (link : Q + (hash message / xModOrder K) • G = W)
    (sm : W + alpha₁ • K = alpha₀ • K)
    (hfresh : Fresh log message (xModOrder K, (alpha₀ - alpha₁) * xModOrder K)) :
    ClaimWin xModOrder G Q hash log
      ⟨message, (xModOrder K, (alpha₀ - alpha₁) * xModOrder K), K⟩ := by
  exact ⟨recoveredSignaturePoint xModOrder hW hr link sm,
    recoveredSignatureValid xModOrder hK hW hr link sm, hfresh⟩

end DeviceBinding.Signing
