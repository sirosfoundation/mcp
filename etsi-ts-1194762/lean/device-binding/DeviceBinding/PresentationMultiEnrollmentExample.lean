-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PresentationMultiEnrollment
import DeviceBinding.CanonicalEnrollment

namespace DeviceBinding

set_option exponentiation.threshold 1024
private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

private def exampleSecret (other : Bool) : {s : P256Scalar // s ≠ 0} :=
  if other then ⟨2, by decide⟩ else ⟨1, by decide⟩

private def exampleRegistry : PresentationEnrollmentRegistry Bool 5 128 4 where
  selectorIndex := 0
  selector other := if other then 1 else 0
  deviceIndex := Fin.succ
  selector_separate j := (Fin.succ_ne_zero j).symm
  publicKey other := (exampleSecret other).val • p256Generator
  enrollment other := signingKeyEnrollment 128 (Or.inr (Or.inr rfl)) (exampleSecret other)

private theorem exampleKeysDistinct : exampleRegistry.publicKey false ≠ exampleRegistry.publicKey true := by
  intro heq
  change (1 : P256Scalar) • p256Generator = (2 : P256Scalar) • p256Generator at heq
  have hz : ((1 : P256Scalar) - 2) • p256Generator = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact heq
  exact (smul_ne_zero (show (1 : P256Scalar) - 2 ≠ 0 by decide) p256Generator_ne_zero) hz

private theorem exampleSeparates : exampleRegistry.Separates false := by
  intro other hselector
  cases other
  · rfl
  · exact ((show (1 : BLSScalar) ≠ 0 by decide) hselector).elim

private def exampleVector (other : Bool) : Fin 5 → BLSScalar :=
  Fin.cases (exampleRegistry.selector other) fun j : Fin 4 =>
    ((exampleRegistry.enrollment other).issuedLimbs.getD j.val 0 : BLSScalar)

private def exampleIssuance (other : Bool) : RegisteredPresentationIssuance exampleRegistry where
  owner := other
  record := ⟨exampleRegistry.publicKey other, 0, exampleVector other⟩
  selector_signed := rfl
  publicKey_matches := rfl
  limbs_signed := by
    have hlen : (exampleRegistry.enrollment other).issuedLimbs.length = 4 :=
      (exampleRegistry.enrollment other).issued.2.1
    apply List.ext_getElem (by simpa only [List.length_ofFn] using hlen.symm)
    intro j _ hj
    rw [List.getElem_ofFn]
    change (↑((exampleRegistry.enrollment other).issuedLimbs.getD j 0) : BLSScalar).val = _
    rw [List.getD_eq_getElem _ _ hj]
    exact ZMod.val_natCast_of_lt
      (((exampleRegistry.enrollment other).issued.2.2.1 _ (List.getElem_mem hj)).trans (by decide))

/-- Two different P-256 enrollments have full signed vectors under one domain.
    Both vectors carry their registered limbs and appear in the same log. A
    genuine disclosure of the other enrollment selects its owner and cannot
    select the challenge target. -/
theorem presentation_multiEnrollment_two_same_domain_issuances :
    ∃ (registry : PresentationEnrollmentRegistry Bool 5 128 4)
      (alice bob : RegisteredPresentationIssuance registry),
      alice.owner = false ∧ bob.owner = true ∧
      alice.record.publicKey ≠ bob.record.publicKey ∧ alice.record.domain = bob.record.domain ∧
      alice.record.messages ≠ bob.record.messages ∧ registry.Separates alice.owner ∧
      let issued := [alice, bob].map RegisteredPresentationIssuance.record
      let aliceDisclosed := [(registry.selectorIndex, alice.record.messages registry.selectorIndex)]
      let bobDisclosed := [(registry.selectorIndex, bob.record.messages registry.selectorIndex)]
      alice.record ∈ issued ∧ bob.record ∈ issued ∧
      EnrollmentSelectorMatches registry.selectorIndex (registry.selector alice.owner) aliceDisclosed ∧
      EnrollmentSelectorMatches registry.selectorIndex (registry.selector bob.owner) bobDisclosed ∧
      ¬ EnrollmentSelectorMatches registry.selectorIndex (registry.selector alice.owner) bobDisclosed := by
  let alice := exampleIssuance false
  let bob := exampleIssuance true
  have hdiff : exampleRegistry.selector true ≠ exampleRegistry.selector false := by decide
  have ha : EnrollmentSelectorMatches exampleRegistry.selectorIndex (exampleRegistry.selector alice.owner)
      [(exampleRegistry.selectorIndex, alice.record.messages exampleRegistry.selectorIndex)] := by
    simp [EnrollmentSelectorMatches, alice.selector_signed]
  have hb : EnrollmentSelectorMatches exampleRegistry.selectorIndex (exampleRegistry.selector bob.owner)
      [(exampleRegistry.selectorIndex, bob.record.messages exampleRegistry.selectorIndex)] := by
    simp [EnrollmentSelectorMatches, bob.selector_signed]
  refine ⟨exampleRegistry, alice, bob, rfl, rfl, exampleKeysDistinct, rfl, ?_, exampleSeparates,
    by simp, by simp, ha, hb, fun h => hdiff (hb.value_eq h)⟩
  intro hm
  apply hdiff
  exact bob.selector_signed.symm.trans ((congrFun hm _).symm.trans alice.selector_signed)

end DeviceBinding
