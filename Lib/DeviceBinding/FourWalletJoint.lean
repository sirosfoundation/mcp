-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.FourWalletContext
import DeviceBinding.FourWalletVector
import DeviceBinding.FourWalletRetry
import DeviceBinding.G1TwoCredentialPrivacy

/-! A common signed credential, public view and set of clean preparations
for the registered six-message wallet. No per-blinding premises are inputs. -/
namespace DeviceBinding.AcceptedTranscript.FourWallet.Parameters
open G9 CanonicalFourSlot G2 G1 Socket OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxRecDepth 9000
set_option maxHeartbeats 1500000

variable (p : Parameters) (read : DisclosureScalarMap 6) (n : Nonce)
variable (d : {s : P256Scalar // s ≠ 0}) (e : BLSScalar)

local notation "pub" => p.publicData read n
local notation "w" => credential d p.gen p.domain p.x e

/-- Exactly the basic BBS nondegeneracy tests after choosing the exponent
and the message vector. These refer to the unblinded credential. -/
structure Signable : Prop where
  exponent : e ≠ 0
  denominator : p.x + e ≠ 0
  point : Bm p.gen p.domain (messages d) ≠ 0

theorem disclosure_match : (pub).disclosedMatches w :=
  (pub).disclosedMatches_hidden w (fun _ => rfl) rfl

theorem pseudonym_match : (pub).nymMatches w := by
  apply PublicParameters.nymMatches_one
  change messages d 1 • p.op = p.op
  rw [messages_seed, one_smul]

theorem admitted (ok : p.Signable d e) : (pub).admitted w p.x := by
  have equation := credential_signature d p.gen p.domain p.x e ok.denominator ok.point
  refine (pub).admitted_of_credential w p.x equation rfl ok.exponent ok.point ?_ ?_ (by decide)
    ?_ (p.pseudonym_match read n d e) p.op_ne p.op_diff d.property
    (signingKeyEnrollment 128 (Or.inr (Or.inr rfl)) d) (messages_limbs d)
  · exact Nat.zero_le _
  · change (messages d 0).val ≤ 40176
    rw [messages_date]
    decide
  · intro j
    change messages d 1 ≠ 0
    rw [messages_seed]
    exact one_ne_zero

theorem registered :
    ∀ r, let D := ((pub).issued w r).core.points p.ped
      (∀ j, D j ≠ 0) → registrationAtLimbCount (h := (pub).holder w r D) (base := p.base read n)
        ((p.context read n).deviceContext_length D _ _ _) (p.context read n) p.bp₂ p.digest :=
  (pub).walletRegistrationAllHidden w (fun _ => rfl) rfl p.distinct p.domainRead rfl validTransfer

/-- All six commitments can be nonidentity simultaneously. The same
blindings witness actual admission and registration of this preparation. -/
theorem clean_preparation (ok : p.Signable d e) :
    ∃ r : Fin 6 → BLSScalar, let D := ((pub).issued w r).core.points p.ped
      (∀ j, D j ≠ 0) ∧ ((pub).holder w r D).Admitted p.x ∧
        registrationAtLimbCount (h := (pub).holder w r D) (base := p.base read n)
          ((p.context read n).deviceContext_length D _ _ _) (p.context read n) p.bp₂ p.digest := by
  let r := recoverBlindings p.ped p.cyclic (messages d) id (fun _ => p.op)
  have heq : ((pub).issued w r).core.points p.ped = fun _ => p.op :=
    points_recover p.ped p.cyclic (messages d) id (fun _ => p.op)
  have clean : ∀ j, ((pub).issued w r).core.points p.ped j ≠ 0 := by
    rw [heq]
    exact fun _ => p.op_ne
  exact ⟨r, clean, p.admitted read n d e ok r clean, p.registered read n d e r clean⟩

/-- The probability and simulation statements concern the same randomized
wallet, issuer, request and credential. The public pseudonym is the permitted
one-coefficient scope value, and no raw attribute is disclosed. -/
theorem simultaneous {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (ok : p.Signable d e) (salts : FourWalletRetry.DigestBound (p.context read n) p.digest) :
    (Pr{let b ← ((pub).wallet w >>=
        verifyWalletObservation (p.context read n) p.bp₂ p.digest pairing)}[b = false] ≤
      (2 ^ 123 : ℝ≥0∞)⁻¹) ∧
    viewDistance ((pub).wallet w) ((pub).simulator p.x) ≤
      preparationSamplerLoss 6 + (pub).stageLoss := by
  have valid := p.admitted read n d e ok
  have empty : (p.context read n).disclosedBytes = [] := rfl
  constructor
  · exact FourWalletRetry.wallet_failure_le _ _ _ pairing (by rw [empty]; simp) valid
      (p.registered read n d e) rfl rfl rfl salts
  · exact (pub).registeredFourEntryPrivacy _ _ (p.disclosure_match read n d e)
      (p.pseudonym_match read n d e) valid tomHT_ne_zero (show 0 < 4 * 2 by decide)

end DeviceBinding.AcceptedTranscript.FourWallet.Parameters
