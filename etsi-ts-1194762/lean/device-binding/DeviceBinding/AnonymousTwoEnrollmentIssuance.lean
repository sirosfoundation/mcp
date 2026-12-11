-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousTwoKeyRegistration
import DeviceBinding.ConfiguredBbsIssuer

namespace DeviceBinding.AnonymousEnrollment

open OracleComp OracleSpec SharedShaReplay Socket AcceptedTranscript CanonicalFourSlot
open SharedShaReplay.AuxiliaryCommon

private local instance : Module P256Scalar P256Point :=
  p256ScalarModule p256_order_annihilates

/-- Two fixed nonzero secrets used to exhibit a branch of the honest-key draw. -/
noncomputable def twoEnrollmentKeys (who : Fin 2) : EnrollmentSecret :=
  if who = 0 then ⟨1, one_ne_zero⟩ else ⟨2, by decide⟩

theorem twoEnrollmentKeys_supported : twoEnrollmentKeys ∈ support (sampleHonestKeys 2) :=
  mem_sampleHonestKeys _

theorem twoKeys_register_of_distinct (keys : Fin 2 → EnrollmentSecret)
    (different : (keys 0).val ≠ (keys 1).val) :
    ∃ registry : Registry 2 0, register (honestPublicKey ∘ keys) Fin.elim0 = some registry := by
  have distinct : Function.Injective (fun i : Fin 2 => (honestPublicKey (keys i)).val) := by
    intro a b same
    have zero : ((keys a).val - (keys b).val) • p256Generator = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact same
    have eq := sub_eq_zero.mp ((smul_eq_zero.mp zero).resolve_right p256Generator_ne_zero)
    fin_cases a <;> fin_cases b <;> first | rfl | exact (different eq).elim | exact (different eq.symm).elim
  have injective : Function.Injective (fun owner : Owner 2 0 =>
      (Sum.elim (honestPublicKey ∘ keys) Fin.elim0 owner).val) := by
    rintro (a | a) (b | b) same
    · exact congrArg Sum.inl (distinct same)
    · exact Fin.elim0 b
    · exact Fin.elim0 a
    · exact Fin.elim0 a
  exact ⟨⟨_, injective⟩, by simp [register, injective]⟩

theorem twoEnrollmentKeys_register :
    ∃ registry : Registry 2 0, register (honestPublicKey ∘ twoEnrollmentKeys) Fin.elim0 = some registry := by
  apply twoKeys_register_of_distinct
  change (1 : P256Scalar) ≠ 2
  decide

variable {L width limbs honest controlled : Nat}

/-- Fill the designated signed positions with the actual registered device
limbs. The other signed fields are supplied by the credential client. -/
noncomputable def enrolledMessages (schema : Schema L width limbs) (key : PublicKey)
    (other : Fin L → BLSScalar) (i : Fin L) : BLSScalar := by
  classical
  exact if h : ∃ j, schema.deviceIndex j = i then
    ((canonicalDeviceEnrollment width schema.widthValid key.val key.property).issuedLimbs.getD h.choose.val 0 : BLSScalar)
  else other i

theorem enrolledMessages_at_limb (schema : Schema L width limbs) (key : PublicKey)
    (other : Fin L → BLSScalar) (j : Fin limbs) :
    enrolledMessages schema key other (schema.deviceIndex j) =
      ((canonicalDeviceEnrollment width schema.widthValid key.val key.property).issuedLimbs.getD j.val 0 : BLSScalar) := by
  classical
  let h : ∃ i, schema.deviceIndex i = schema.deviceIndex j := ⟨j, rfl⟩
  unfold enrolledMessages
  rw [dite_eq_left h, schema.distinctIndexes h.choose_spec]

theorem enrolledMessages_limbs (schema : Schema L width limbs) (key : PublicKey)
    (other : Fin L → BLSScalar) :
    List.ofFn (fun j => (enrolledMessages schema key other (schema.deviceIndex j)).val) =
      (canonicalDeviceEnrollment width schema.widthValid key.val key.property).issuedLimbs := by
  let enrolled := canonicalDeviceEnrollment width schema.widthValid key.val key.property
  have length : enrolled.issuedLimbs.length = limbs := enrolled.issued.2.1.trans schema.limbCount.symm
  apply List.ext_getElem (by simpa only [List.length_ofFn] using length.symm)
  intro j hj available
  rw [List.getElem_ofFn, enrolledMessages_at_limb]
  change (↑(enrolled.issuedLimbs.getD j 0) : BLSScalar).val = _
  rw [List.getD_eq_getElem _ _ available]
  apply ZMod.val_natCast_of_lt
  have bound := enrolled.issued.2.2.1 _ (List.getElem_mem available)
  apply bound.trans
  rcases schema.widthValid with w | w | w <;> rw [w] <;> decide

theorem admit_enrolledMessages (registry : Registry honest controlled) (schema : Schema L width limbs)
    (domain : BLSScalar) (owner : Owner honest controlled) (other : Fin L → BLSScalar) :
    ∃ entry : Issuance registry schema,
      admit registry schema domain owner (enrolledMessages schema (registry.publicKey owner) other) = some entry := by
  have fits : matchesIssuedDeviceValues schema.deviceIndex (registry.enrollment schema owner).issuedLimbs
      (enrolledMessages schema (registry.publicKey owner) other) = true := by
    simp only [matchesIssuedDeviceValues, decide_eq_true_eq]
    exact enrolledMessages_limbs schema (registry.publicKey owner) other
  simp [admit, fits]

variable {G1 : Type}

/-- The two pre-nonce calls use the same issuer, one event per registered
device, and keep the returned credentials for the presentation wallet. -/
noncomputable def issueBoth (schema : Schema L width limbs) (other : Fin 2 → Fin L → BLSScalar)
    (publicKeys : Owner 2 0 → PublicKey) :
    OracleComp (IssueClient 2 0 L G1) (Option (G1 × BLSScalar) × Option (G1 × BLSScalar)) := do
  let alice ← (IssueClient 2 0 L G1).query (.inr (.inl 0, enrolledMessages schema (publicKeys (.inl 0)) (other 0)))
  let bob ← (IssueClient 2 0 L G1).query (.inr (.inl 1, enrolledMessages schema (publicKeys (.inl 1)) (other 1)))
  pure (alice, bob)

theorem issueBoth_exact (I : Issuer BLSScalar G1 L) (key : I.K)
    (registry : Registry 2 0) (schema : Schema L width limbs) (other : Fin 2 → Fin L → BLSScalar)
    (sigAlice sigBob : G1 × BLSScalar)
    (alice : I.sign key (enrolledMessages schema (registry.publicKey (.inl 0)) (other 0)) = some sigAlice)
    (bob : I.sign key (enrolledMessages schema (registry.publicKey (.inl 1)) (other 1)) = some sigBob) :
    ∃ a b : Issuance registry schema,
      a.owner = .inl 0 ∧ b.owner = .inl 1 ∧
      a.record.domain = I.dom (I.pk key) ∧ b.record.domain = I.dom (I.pk key) ∧
      a.record.messages = enrolledMessages schema (registry.publicKey (.inl 0)) (other 0) ∧
      b.record.messages = enrolledMessages schema (registry.publicKey (.inl 1)) (other 1) ∧
      (simulateQ (issueStep I key registry schema) (issueBoth schema other registry.publicKey)).run [] =
        pure ((some sigAlice, some sigBob), [b, a]) := by
  obtain ⟨a, aOk⟩ := admit_enrolledMessages registry schema (I.dom (I.pk key)) (.inl 0) (other 0)
  obtain ⟨b, bOk⟩ := admit_enrolledMessages registry schema (I.dom (I.pk key)) (.inl 1) (other 1)
  obtain ⟨aOwner, aDomain, aMessages⟩ := admit_exact aOk
  obtain ⟨bOwner, bDomain, bMessages⟩ := admit_exact bOk
  refine ⟨a, b, aOwner, bOwner, aDomain, bDomain, aMessages, bMessages, ?_⟩
  simp only [issueBoth, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, issueStep,
    aOk, bOk, aMessages, bMessages, alice, bob, StateT.run_modify, StateT.run_pure, simulateQ_pure, pure_bind]

variable [AddCommGroup G1] [Module BLSScalar G1]

/-- The guarded BBS signature given the scalar read at its signing address. -/
noncomputable def checkedBbsSign (generators : SigGens G1 L) (domain x e : BLSScalar)
    (messages : Fin L → BLSScalar) : Option (G1 × BLSScalar) := by
  classical
  let B := Bm generators domain messages
  exact if x = 0 ∨ e = 0 ∨ x + e = 0 ∨ B = 0 then none else some ((x + e)⁻¹ • B, e)

theorem checkedBbsSign_success (generators : SigGens G1 L) (domain x e : BLSScalar)
    (messages : Fin L → BLSScalar) (key : x ≠ 0) (exponent : e ≠ 0) (denom : x + e ≠ 0)
    (numerator : Bm generators domain messages ≠ 0) :
    let A := (x + e)⁻¹ • Bm generators domain messages
    checkedBbsSign generators domain x e messages = some (A, e) ∧
      SigEq generators domain x messages A e := by
  dsimp only
  refine ⟨by simp [checkedBbsSign, key, exponent, denom, numerator],
    smul_ne_zero (inv_ne_zero denom) numerator, ?_⟩
  rw [smul_smul, mul_inv_cancel₀ denom, one_smul]

/-- One configured BLS key and its actual guarded BBS signing operation.
The exponent function is the deployment's scalar reply at the signing input. -/
noncomputable def configuredCoreIssuer (setup : BbsIssuerSetup L)
    (key : ConfiguredBbsSigningKey setup) (exponent : (Fin L → BLSScalar) → BLSScalar) :
    Issuer BLSScalar BlsG1 L :=
  setup.issuerModel (pure ()) (fun _ => key) (fun _ messages =>
    checkedBbsSign setup.generators key.domain key.scalar (exponent messages) messages)

/-- Under the ordinary CoreSign nonzero guards, the real two calls through
the registered issuer both return a signature satisfying the BBS equation. -/
theorem issueBoth_configuredCore (setup : BbsIssuerSetup L) (key : ConfiguredBbsSigningKey setup)
    (exponent : (Fin L → BLSScalar) → BLSScalar) (registry : Registry 2 0)
    (schema : Schema L width limbs) (other : Fin 2 → Fin L → BLSScalar)
    (guard : ∀ i, let m := enrolledMessages schema (registry.publicKey (.inl i)) (other i)
      exponent m ≠ 0 ∧ key.scalar + exponent m ≠ 0 ∧ Bm setup.generators key.domain m ≠ 0) :
    let I := configuredCoreIssuer setup key exponent
    ∃ (sigAlice sigBob : BlsG1 × BLSScalar) (a b : Issuance registry schema),
      a.owner = .inl 0 ∧ b.owner = .inl 1 ∧ a.record.domain = key.domain ∧ b.record.domain = key.domain ∧
      SigEq setup.generators key.domain key.scalar a.record.messages sigAlice.1 sigAlice.2 ∧
      SigEq setup.generators key.domain key.scalar b.record.messages sigBob.1 sigBob.2 ∧
      (simulateQ (issueStep I () registry schema) (issueBoth schema other registry.publicKey)).run [] =
        pure ((some sigAlice, some sigBob), [b, a]) := by
  intro I
  have nonzero : key.scalar ≠ 0 := by
    intro zero
    exact key.nonidentity (by rw [zero, zero_smul]; rfl)
  let m := fun i => enrolledMessages schema (registry.publicKey (.inl i)) (other i)
  have signs (i : Fin 2) := checkedBbsSign_success setup.generators key.domain key.scalar (exponent (m i))
    (m i) nonzero (guard i).1 (guard i).2.1 (guard i).2.2
  obtain ⟨a, b, alice, bob, adom, bdom, amsg, bmsg, run⟩ :=
    issueBoth_exact I () registry schema other _ _ (signs 0).1 (signs 1).1
  exact ⟨_, _, a, b, alice, bob, adom, bdom,
    amsg ▸ (signs 0).2, bmsg ▸ (signs 1).2, run⟩

end DeviceBinding.AnonymousEnrollment
