-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.RegisteredAccountSetup

/-! # Two registered OCTETS accounts with one issuer

The same public table maps both account words. Bob submits Alice's scalar in
the reserved slot and his own true P-256 limbs. The issuer admits the request
under Bob's enrollment and signs Bob's scalar in that slot. The two words
must have distinct mapped scalars for this registration policy to admit Bob.
-/

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open SharedShaXmd MultiEnrollmentPreNonce CanonicalFourSlot

private abbrev width128 : (128 : Nat) = 64 ∨ (128 : Nat) = 96 ∨ (128 : Nat) = 128 :=
  Or.inr (Or.inr rfl)

private def candidateVector {Q : P256Point} (e : DeviceEnrollment 128 Q) (claimed : BLSScalar) :
    Fin 5 → BLSScalar :=
  Fin.cases claimed fun j : Fin 4 => (e.issuedLimbs.getD j.val 0 : BLSScalar)

private theorem candidateVector_matches {Q : P256Point} (e : DeviceEnrollment 128 Q) (claimed : BLSScalar) :
    matchesIssuedDeviceValues Fin.succ e.issuedLimbs (candidateVector e claimed) = true := by
  apply decide_eq_true
  have len : e.issuedLimbs.length = 4 := e.issued.2.1
  apply List.ext_getElem (by simpa only [List.length_ofFn] using len.symm)
  intro j _ hj
  rw [List.getElem_ofFn]
  change (↑(e.issuedLimbs.getD j 0) : BLSScalar).val = _
  rw [List.getD_eq_getElem _ _ hj]
  exact ZMod.val_natCast_of_lt ((e.issued.2.2.1 _ (List.getElem_mem hj)).trans (by decide))

/-- The policy admits two vectors under the same issuer domain, with different
keys and different signed account scalars, even when both request Alice's
scalar. This is the actual admission procedure called by the signing oracle. -/
theorem registeredAccount_two_issuances (table : ByteArray → BindingDigest) (aliceWord bobWord : ByteArray)
    {Q : P256Point} (alice : DeviceEnrollment 128 Q) (bob : OtherDeviceKey Q) (domain : BLSScalar)
    (distinct : (disclosureOctetsAt table bobWord : BLSScalar) ≠ (disclosureOctetsAt table aliceWord : BLSScalar)) :
    let a : BLSScalar := disclosureOctetsAt table aliceWord
    let b : BLSScalar := disclosureOctetsAt table bobWord
    let registry := registeredAccountRegistry Q alice width128 a (0 : Fin 5) Fin.succ
      (fun j => (Fin.succ_ne_zero j).symm)
    let other : Option (OtherRegisteredAccount Q a) := some (bob, ⟨b, distinct⟩)
    let v := candidateVector (registry.enrollment other) a
    ∃ x y : RegisteredPresentationIssuance registry,
      admit registry domain none (candidateVector alice a) = some x ∧
      admit registry domain other v = some y ∧
      x.record.domain = domain ∧ y.record.domain = domain ∧ x.record.publicKey = Q ∧
      y.record.publicKey = bob.val ∧ x.record.messages 0 = a ∧ v 0 = a ∧ y.record.messages 0 = b ∧
      y.record.messages 0 ≠ x.record.messages 0 := by
  dsimp only
  let r := registeredAccountRegistry Q alice width128 (disclosureOctetsAt table aliceWord : BLSScalar)
    (0 : Fin 5) Fin.succ (fun j => (Fin.succ_ne_zero j).symm)
  let a : BLSScalar := disclosureOctetsAt table aliceWord
  let b : BLSScalar := disclosureOctetsAt table bobWord
  let other : Option (OtherRegisteredAccount Q a) := some (bob, ⟨b, distinct⟩)
  obtain ⟨x, hx, xid, xdom, _⟩ := admit_some r domain none (candidateVector alice a)
    (candidateVector_matches alice a)
  obtain ⟨y, hy, yid, ydom, _⟩ := admit_some r domain other (candidateVector (r.enrollment other) a)
    (candidateVector_matches (r.enrollment other) a)
  have xpk := x.publicKey_matches.trans (congrArg r.publicKey xid)
  have ypk := y.publicKey_matches.trans (congrArg r.publicKey yid)
  have xmsg := x.selector_signed.trans (congrArg r.selector xid)
  have ymsg := y.selector_signed.trans (congrArg r.selector yid)
  change x.record.messages 0 = a at xmsg
  change y.record.messages 0 = b at ymsg
  exact ⟨x, y, hx, hy, xdom, ydom, xpk, ypk, xmsg, rfl, ymsg, fun h => distinct (ymsg.symm.trans (h.trans xmsg))⟩

/-- A concrete public function and two byte strings witness the distinct-label
premise. This is a feasibility example for the random-function space. -/
theorem registeredAccount_distinct_octet_labels_feasible :
    ∃ (table : ByteArray → BindingDigest) (aliceWord bobWord : ByteArray),
      (disclosureOctetsAt table bobWord : BLSScalar) ≠ (disclosureOctetsAt table aliceWord : BLSScalar) := by
  let aliceWord := ByteArray.mk #[0]
  let bobWord := ByteArray.mk #[1]
  let table : ByteArray → BindingDigest := fun key =>
    if key = b0Key bobWord disclosureOctetsTag ∨ key = blockKey 1 1 disclosureOctetsTag then 1 else 0
  refine ⟨table, aliceWord, bobWord, ?_⟩
  have hwords : aliceWord ≠ bobWord := by decide
  have ha : table (b0Key aliceWord disclosureOctetsTag) = 0 := by
    simp [table, (b0Key_injective disclosureOctetsTag).ne hwords, b0Key_ne_blockKey]
  have hb : table (b0Key bobWord disclosureOctetsTag) = 1 := by simp [table]
  have h0 : (0 : BindingDigest) ≠ 1 := by decide
  have diff := (blockKey_digest_injective 1 disclosureOctetsTag).ne h0
  change blockKey 0 1 disclosureOctetsTag ≠ blockKey 1 1 disclosureOctetsTag at diff
  have first0 : table (blockKey 0 1 disclosureOctetsTag) = 0 := by
    simp [table, (b0Key_ne_blockKey bobWord disclosureOctetsTag 0 1).symm, diff]
  have first1 : table (blockKey 1 1 disclosureOctetsTag) = 1 := by simp [table]
  have last0 (seed : Nat) : table (blockKey seed 2 disclosureOctetsTag) = 0 := by
    simp [table, (b0Key_ne_blockKey bobWord disclosureOctetsTag seed 2).symm,
      (blockKeys_round_ne 1 seed disclosureOctetsTag disclosureOctetsTag).symm]
  have oneval : (1 : BindingDigest).val = 1 := rfl
  have zeroval : (0 : BindingDigest).val = 0 := rfl
  simp only [disclosureOctetsAt, fixedExpand, ha, hb, oneval, zeroval, first0, first1, last0]
  change ((bbsScalarView (toFieldWord (output 1 0)) : BLSScalar)) ≠
    ((bbsScalarView (toFieldWord (output 0 0)) : BLSScalar))
  unfold bbsScalarView
  rw [toFieldWord_output_val, toFieldWord_output_val]
  decide

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
