-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousEnrollmentReplay

/-! # Selecting the honest challenger key after recovery

For a fixed returned signature, the retained digest and nonce point determine
at most one registered verifying key. The reduction can inspect the finite
list of public honest keys after extraction. This selection uses neither an
issuance record nor a device identifier in the verifier input.
-/

namespace DeviceBinding.AnonymousEnrollment
open Socket

private local instance : Module P256Scalar P256Point :=
  p256ScalarModule p256_order_annihilates

variable {honest controlled L width limbs : Nat} {G1 PK Nonce : Type}

/-- Check both the signature and the exact retained point for each honest
registered key. The scan makes no signing or hash queries. -/
noncomputable def selectHonestKey (registry : Registry honest controlled)
    (accepted : RetainedAcceptance G1 L limbs) (signature : Signing.Signature P256Scalar) :
    Option (Fin honest) := by
  classical
  exact (List.finRange honest).find? fun i =>
    decide (accepted.SignatureFits (registry.publicKey (.inl i)).val signature)

theorem selectHonestKey_eq_some_iff (registry : Registry honest controlled)
    (accepted : RetainedAcceptance G1 L limbs) (signature : Signing.Signature P256Scalar)
    (who : Fin honest) :
    selectHonestKey registry accepted signature = some who ↔
      accepted.SignatureFits (registry.publicKey (.inl who)).val signature := by
  classical
  unfold selectHonestKey
  let valid := fun i : Fin honest =>
    decide (accepted.SignatureFits (registry.publicKey (.inl i)).val signature)
  change (List.finRange honest).find? valid = some who ↔ _
  constructor
  · intro found
    exact of_decide_eq_true (List.find?_some (p := valid) found)
  · intro fits
    have existsKey : ((List.finRange honest).find? valid).isSome :=
      List.find?_isSome.mpr ⟨who, List.mem_finRange who, decide_eq_true fits⟩
    cases found : (List.finRange honest).find? valid with
    | none => simp [found] at existsKey
    | some i =>
      have other : accepted.SignatureFits (registry.publicKey (.inl i)).val signature :=
        of_decide_eq_true (List.find?_some (p := valid) found)
      have same : (Sum.inl i : Owner honest controlled) = .inl who :=
        registry.distinct (other.key_eq fits)
      exact congrArg some (Sum.inl.inj same)

variable [AddCommGroup G1] [Module BLSScalar G1] {schema : Schema L width limbs}

/-- On an explained honest-key recovery, a fresh returned signature wins
the ECDSA strong forgery check for the key obtained by the public scan.
The digest equality connects the retained read to the signing challenger.
The full log contains the original and the physical replay calls. -/
theorem Explains.selectHonestKey_claimWin (pg : PedGens G1)
    {original : Original schema PK Nonce G1 honest controlled}
    {accepted : RetainedAcceptance G1 L limbs} {witness : Recovery L limbs}
    {entry : Issuance original.registry schema} {who : Fin honest}
    (explains : Explains pg original accepted witness entry) (owner : entry.owner = .inl who)
    (replayOnly : Logs honest) (fresh : FullSignatureFresh original replayOnly who accepted witness.signature)
    (hash : ByteArray → P256Scalar)
    (read : hash accepted.view.target.message = InnerDigestSigning.p256Representative accepted.digest) :
    selectHonestKey original.registry accepted witness.signature = some who ∧
      Signing.ClaimWin p256XModOrder p256Generator (original.registry.publicKey (.inl who)).val
        hash ((LogViews.mk original.originalLogs replayOnly).full who)
        ⟨accepted.view.target.message, witness.signature, accepted.view.target.presentedK⟩ := by
  have fits := explains.signature
  rw [entry.publicKey_matches, owner] at fits
  refine ⟨(selectHonestKey_eq_some_iff ..).2 fits, ?_⟩
  exact ⟨by simpa only [read] using fits.1, by simpa only [read] using fits.2, fresh⟩

end DeviceBinding.AnonymousEnrollment
