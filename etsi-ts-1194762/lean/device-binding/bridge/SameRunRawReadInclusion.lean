-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.RegisteredSchemaAverage
import DeviceBinding.EnrolledSourceEvent

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon

open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding AuxiliaryXmd CanonicalFourSlot Socket

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

private theorem fixed_runVerifierReads {A : Type} (table : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (P : OracleComp VerifierReads A) :
    simulateQ (Signing.Table.fixed table) (runVerifierReads shake P) =
      pure (evalVerifierReads table shake P) := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q next ih =>
    cases q with
    | inl key =>
      simpa [runVerifierReads, evalVerifierReads, raw, Signing.Table.fixed, simulateQ_bind, simulateQ_spec_query]
        using ih (table key)
    | inr key =>
      simpa [runVerifierReads, evalVerifierReads, simulateQ_bind, simulateQ_spec_query] using ih (shake key)

variable {G1 Out State Nonce : Type} {limbs L : Nat} {cfg : TransferConfig}
variable [SampleableType Nonce]

private theorem originalReadVerifier_fixed_mono
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128) (wallet : OracleComp Client Out)
    (log : SigningLog) (table : ByteArray → BindingDigest)
    (full selected : Out → OracleComp VerifierReads (Option ByteArray))
    (point : ∀ shake out log, sourceUnsigned log (evalVerifierReads table shake (full out)) = true →
      sourceUnsigned log (evalVerifierReads table shake (selected out)) = true) :
    adv (simulateQ (Signing.Table.fixed table) (originalReadVerifier secret outsideShake wallet log full)) ≤
      adv (simulateQ (Signing.Table.fixed table) (originalReadVerifier secret outsideShake wallet log selected)) := by
  simp only [adv, originalReadVerifier, simulateQ_bind, Signing.simulateQ_fixed_liftCoins,
    compileFixed, simulateQ_pure, fixed_runVerifierReads, pure_bind]
  apply prEvent_bind_mono_of_forall_le
  intro x
  apply prEvent_bind_mono_of_forall_le
  intro z
  let shake := joinedShake outsideShake x.1
  let a := sourceUnsigned z.1.2 (evalVerifierReads table shake (full z.1.1))
  let b := sourceUnsigned z.1.2 (evalVerifierReads table shake (selected z.1.1))
  change Pr{let v ← pure a}[v = true] ≤ Pr{let v ← pure b}[v = true]
  by_cases accepts : a = true
  · have chosen : b = true := point shake z.1.1 z.1.2 accepts
    simp [accepts, chosen]
  · have rejects := Bool.eq_false_iff.mpr accepts
    simp [rejects]

private theorem randomProvisionedRead_le_of_fixed
    (payload : ByteArray) (issuers : Nat → Issuer BLSScalar G1 L)
    (full selected : ∀ a, (issuers a).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (outsideShake : ByteArray → Prefix128) (signedIndex : Fin limbs → Fin L)
    (pre : ∀ a, (issuers a).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (cache : Cache)
    (point : ∀ a (k : (issuers a).K) n table shake out log,
      (∀ key word, cache key = some word → table key = word) →
      a = bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag)) →
      sourceUnsigned log (evalVerifierReads table shake (full a ((issuers a).pk k) n out)) = true →
      sourceUnsigned log (evalVerifierReads table shake (selected a ((issuers a).pk k) n out)) = true) :
    adv (Prod.fst <$> runPublic (randomProvisionedRead payload issuers full width outsideShake signedIndex pre wallet) cache) ≤
      adv (Prod.fst <$> runPublic (randomProvisionedRead payload issuers selected width outsideShake signedIndex pre wallet) cache) := by
  apply lazy_adv_mono_of_fixed_from
  intro table agrees
  simp only [adv, randomProvisionedRead, provisionIssuer, simulateQ_bind, nativeExpand_fixed,
    pure_bind, enrolledReadVerifier, Signing.simulateQ_fixed_liftCoins]
  apply prEvent_bind_mono_of_forall_le
  intro d
  apply prEvent_bind_mono_of_forall_le
  intro k
  apply prEvent_bind_mono_of_forall_le
  intro z
  let a := bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag))
  exact originalReadVerifier_fixed_mono d.val outsideShake (wallet z.1.1 z.2 (d.val • p256Generator))
    [] table (full a ((issuers a).pk k) z.2) (selected a ((issuers a).pk k) z.2)
    (fun shake out log => point a k z.2 table shake out log agrees rfl)

/-- Compare two post-wallet readers on the exact same public SHA/SHAKE
    draw, issuing key, nonce, wallet output and physical signing log.
    Only source acceptance on tables extending the genuine cache and
    yielding the actual provisioned domain must imply selected success. -/
theorem mixedRandomProvisionedRead_le_of_sameRun
    (payload : ByteArray) (issuers : Nat → Issuer BLSScalar G1 L)
    (full selected : ∀ a, (issuers a).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (signedIndex : Fin limbs → Fin L)
    (pre : ∀ a, (issuers a).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (cache : Cache)
    (point : ∀ a (k : (issuers a).K) n table shake out log,
      (∀ key word, cache key = some word → table key = word) →
      a = bbsScalarView (toFieldWord (fixedExpand table payload issuerDomainTag)) →
      sourceUnsigned log (evalVerifierReads table shake (full a ((issuers a).pk k) n out)) = true →
      sourceUnsigned log (evalVerifierReads table shake (selected a ((issuers a).pk k) n out)) = true) :
    adv (runMixedPublic (mixedRandomProvisionedRead payload issuers full width signedIndex pre wallet) cache) ≤
      adv (runMixedPublic (mixedRandomProvisionedRead payload issuers selected width signedIndex pre wallet) cache) := by
  obtain ⟨ft, fullLaw⟩ := randomProvisionedRead_lazyPublic_law payload issuers full width signedIndex pre wallet cache
  obtain ⟨st, selectedLaw⟩ := randomProvisionedRead_lazyPublic_law payload issuers selected width signedIndex pre wallet cache
  let keys := ft ∪ st
  have fLaw := (fullLaw keys Finset.subset_union_left).prEvent_eq (· = true)
  have sLaw := (selectedLaw keys Finset.subset_union_right).prEvent_eq (· = true)
  unfold adv
  rw [← fLaw, ← sLaw, runPublic_independent_prelude, runPublic_independent_prelude]
  apply prEvent_bind_mono_of_forall_le
  intro shake
  exact randomProvisionedRead_le_of_fixed payload issuers full selected width (exteriorShakeTable keys shake)
    signedIndex pre wallet cache point

/-- Prepend the same real schema query to both games. Pointwise comparison
    uses its saved true SHA reply and the actual same-table BBS XMD domain. -/
theorem registeredSchema_read_le_of_sameRun
    (address : ByteArray) (payload : BindingDigest → ByteArray) (issuers : BindingDigest → Nat → Issuer BLSScalar G1 L)
    (full selected : ∀ digest a, (issuers digest a).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (signedIndex : Fin limbs → Fin L)
    (pre : ∀ digest a, (issuers digest a).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : BindingDigest → State → Nonce → P256Point → OracleComp Client Out)
    (point : ∀ d a (k : (issuers d a).K) n table shake out log,
      table address = d →
      a = bbsScalarView (toFieldWord (fixedExpand table (payload d) issuerDomainTag)) →
      sourceUnsigned log (evalVerifierReads table shake (full d a ((issuers d a).pk k) n out)) = true →
      sourceUnsigned log (evalVerifierReads table shake (selected d a ((issuers d a).pk k) n out)) = true) :
    let program (read : ∀ d a, (issuers d a).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray)) :
        OracleComp MixedPublicReads Bool := do
      let d ← MixedPublicReads.query (.inl (.inr address))
      mixedRandomProvisionedRead (payload d) (issuers d) (read d) width signedIndex (pre d) (wallet d)
    adv (runMixedPublic (program full) (fun _ => none)) ≤
      adv (runMixedPublic (program selected) (fun _ => none)) := by
  intro program
  unfold program adv
  rw [runMixedPublic_registerSchema_first, runMixedPublic_registerSchema_first]
  apply prEvent_bind_mono_of_forall_le
  intro d
  exact mixedRandomProvisionedRead_le_of_sameRun (payload d) (issuers d) (full d) (selected d) width signedIndex
    (pre d) (wallet d) _ (fun a k n table shake out log agrees =>
      point d a k n table shake out log (agrees address d (by simp)))

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.registeredSchema_read_le_of_sameRun
