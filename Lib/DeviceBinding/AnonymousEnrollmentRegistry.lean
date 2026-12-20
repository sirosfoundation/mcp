-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CanonicalEnrollment
import DeviceBinding.PreNonceIssuance
import DeviceBinding.RandomEnrollmentRead

/-! # Registry and successful issuance for anonymous device enrollment

One fixed schema designates only the signed device coordinates. An issuance
request contains a private registry handle and the full scalar vector. The
issuer checks the ordered limbs and signs that exact vector.
-/

namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec Socket CanonicalFourSlot SharedShaReplay.AuxiliaryCommon

private local instance : Module P256Scalar P256Point :=
  p256ScalarModule p256_order_annihilates

abbrev PublicKey := {Q : P256Point // Q ≠ 0}
abbrev Owner (honest controlled : Nat) := Fin honest ⊕ Fin controlled

def honestPublicKey (secret : EnrollmentSecret) : PublicKey :=
  ⟨secret.val • p256Generator, smul_ne_zero secret.property p256Generator_ne_zero⟩

/-- Each slot receives an independent, uniform nonzero secret. Registration
rejects the run on a duplicate and never resamples. -/
noncomputable def sampleHonestKeys : (count : Nat) → ProbComp (Fin count → EnrollmentSecret)
  | 0 => pure Fin.elim0
  | count + 1 => do
    let secret ← Signing.sampleSigningKey P256Scalar
    let rest ← sampleHonestKeys count
    pure (Fin.cons secret rest)

/-- The same handle can be used repeatedly for renewal. Each public point has
at most one handle, including across honest and controlled ownership. -/
structure Registry (honest controlled : Nat) where
  publicKey : Owner honest controlled → PublicKey
  distinct : Function.Injective fun owner => (publicKey owner).val

open Classical in
/-- Controlled candidates may be chosen after seeing all honest public
points. Any duplicate among either set or across the sets aborts registration.
Controlled points may be related to honest points, with exact copies
rejected. Valid points do not require a separate proof of possession. -/
noncomputable def register {honest controlled : Nat}
    (honestKeys : Fin honest → PublicKey) (controlledKeys : Fin controlled → PublicKey) :
    Option (Registry honest controlled) :=
  let keys := Sum.elim honestKeys controlledKeys
  if valid : Function.Injective (fun owner => (keys owner).val) then some ⟨keys, valid⟩ else none

/-- Registration aborts precisely when the two families together contain a
duplicate point. Games use the unconditioned experiment with this abort. -/
theorem register_eq_none_iff {honest controlled : Nat}
    (honestKeys : Fin honest → PublicKey) (controlledKeys : Fin controlled → PublicKey) :
    register honestKeys controlledKeys = none ↔
      ¬ Function.Injective (fun owner => (Sum.elim honestKeys controlledKeys owner).val) := by
  classical
  by_cases distinct : Function.Injective (fun owner => (Sum.elim honestKeys controlledKeys owner).val) <;>
    simp [register, distinct]

theorem register_no_copied_honest_key {honest controlled : Nat}
    {honestKeys : Fin honest → PublicKey} {controlledKeys : Fin controlled → PublicKey}
    (i : Fin honest) (j : Fin controlled) (same : (honestKeys i).val = (controlledKeys j).val) :
    register honestKeys controlledKeys = none := by
  apply (register_eq_none_iff honestKeys controlledKeys).mpr
  intro distinct
  have crossed : (Sum.inl i : Owner honest controlled) = Sum.inr j := distinct same
  cases crossed

structure Schema (L width limbs : Nat) where
  widthValid : width = 64 ∨ width = 96 ∨ width = 128
  deviceIndex : Fin limbs → Fin L
  distinctIndexes : Function.Injective deviceIndex
  limbCount : limbs = 2 * ((256 + width - 1) / width)

variable {honest controlled L width limbs : Nat}

def Registry.enrollment (registry : Registry honest controlled) (schema : Schema L width limbs)
    (owner : Owner honest controlled) : DeviceEnrollment width (registry.publicKey owner).val :=
  canonicalDeviceEnrollment width schema.widthValid _ (registry.publicKey owner).property

/-- Private metadata for a successful signature at the one issuer. -/
structure Issuance (registry : Registry honest controlled) (schema : Schema L width limbs) where
  owner : Owner honest controlled
  record : PresentationIssuance L
  publicKey_matches : record.publicKey = (registry.publicKey owner).val
  limbs_signed : List.ofFn (fun j => (record.messages (schema.deviceIndex j)).val) =
    (registry.enrollment schema owner).issuedLimbs

def admit (registry : Registry honest controlled) (schema : Schema L width limbs)
    (domain : BLSScalar) (owner : Owner honest controlled) (messages : Fin L → BLSScalar) :
    Option (Issuance registry schema) :=
  if fits : matchesIssuedDeviceValues schema.deviceIndex
      (registry.enrollment schema owner).issuedLimbs messages = true then
    some ⟨owner, ⟨(registry.publicKey owner).val, domain, messages⟩, rfl, of_decide_eq_true fits⟩
  else none

/-- The issuer forwards the full caller-supplied vector. A renewal changes
neither the ownership handle nor any signing history. -/
theorem admit_exact {registry : Registry honest controlled} {schema : Schema L width limbs}
    {domain : BLSScalar} {owner : Owner honest controlled} {messages : Fin L → BLSScalar}
    {entry : Issuance registry schema} (admitted : admit registry schema domain owner messages = some entry) :
    entry.owner = owner ∧ entry.record.domain = domain ∧ entry.record.messages = messages := by
  unfold admit at admitted
  split at admitted
  · cases admitted
    exact ⟨rfl, rfl, rfl⟩
  · cases admitted

/-- Repeated issuance of the same signed device limbs identifies the same
point, even when other credential fields vary between renewals. -/
theorem Issuance.publicKey_eq_of_limbs_eq
    {registry : Registry honest controlled} {schema : Schema L width limbs}
    (a b : Issuance registry schema)
    (same : ∀ j, a.record.messages (schema.deviceIndex j) = b.record.messages (schema.deviceIndex j)) :
    a.record.publicKey = b.record.publicKey := by
  have issuedEq : (registry.enrollment schema a.owner).issuedLimbs =
      (registry.enrollment schema b.owner).issuedLimbs := by
    rw [← a.limbs_signed, ← b.limbs_signed]
    exact congrArg List.ofFn (funext fun j => congrArg ZMod.val (same j))
  rw [a.publicKey_matches, b.publicKey_matches]
  apply p256CanonicalCoordinates_injective
  rw [(registry.enrollment schema a.owner).publicPoint, (registry.enrollment schema b.owner).publicPoint, issuedEq]

theorem Issuance.owner_eq_of_messages_eq
    {registry : Registry honest controlled} {schema : Schema L width limbs}
    (a b : Issuance registry schema) (same : a.record.messages = b.record.messages) :
    a.owner = b.owner := by
  apply registry.distinct
  change (registry.publicKey a.owner).val = (registry.publicKey b.owner).val
  rw [← a.publicKey_matches, ← b.publicKey_matches]
  exact a.publicKey_eq_of_limbs_eq b (fun j => congrFun same (schema.deviceIndex j))

end DeviceBinding.AnonymousEnrollment
