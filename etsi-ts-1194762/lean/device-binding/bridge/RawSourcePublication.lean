-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DisclosurePublicationAuthentication
import DeviceBinding.SharedShaPublicSimulator

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon

open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {Out A : Type}

/-- Exact disclosure rows reached after public lookup on given tables. -/
def publishedRowsAt (plan : Out → List (List ByteArray)) (table : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (out : Out) : List (List Nat) :=
  evalVerifierReads table shake (readAfterDisclosurePublication plan (fun _ rows => rows) pure out)

private theorem evalVerifierReads_mapM {X Y : Type}
    (read : X → OracleComp VerifierReads Y) (table : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (xs : List X) :
    evalVerifierReads table shake (xs.mapM read) = xs.map (fun x => evalVerifierReads table shake (read x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, List.map_cons, evalVerifierReads, simulateQ_bind, simulateQ_pure] at ih ⊢
    rw [ih]
    rfl

/-- Only the public SHA function supplies the ordered published OCTETS
    scalars, at the exact Annex disclosure map addresses. -/
theorem publishedRowsAt_eq_disclosedScalarsAt (plan : Out → List (List ByteArray))
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (out : Out) :
    publishedRowsAt plan table shake out = disclosedScalarsAt table (plan out) := by
  unfold publishedRowsAt readAfterDisclosurePublication disclosedScalarsAt
  rw [bind_pure]
  rw [evalVerifierReads_mapM]
  congr 1
  funext words
  rw [evalVerifierReads_mapM]
  rfl

theorem evalReadAfterDisclosurePublication (plan : Out → List (List ByteArray))
    (pack : Out → List (List Nat) → A) {Result : Type} (read : A → OracleComp VerifierReads Result)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (out : Out) :
    evalVerifierReads table shake (readAfterDisclosurePublication plan pack read out) =
      evalVerifierReads table shake (read (pack out (publishedRowsAt plan table shake out))) := by
  simp only [publishedRowsAt, readAfterDisclosurePublication, evalVerifierReads, simulateQ_bind, simulateQ_pure]
  rfl

/-- Only reachable rows are accepted by the decorated view of a raw
    verifier, using the same read-only public oracle as the original. -/
def guardPublishedRows (plan : Out → List (List ByteArray))
    (read : Out → OracleComp VerifierReads (Option ByteArray))
    (out : Out × List (List Nat)) : OracleComp VerifierReads (Option ByteArray) :=
  readAfterDisclosurePublication plan Prod.mk
    (fun checked => if checked.2 = out.2 then read checked.1 else pure none) out.1

theorem guardPublishedRows_eval (plan : Out → List (List ByteArray))
    (read : Out → OracleComp VerifierReads (Option ByteArray))
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (out : Out × List (List Nat)) :
    evalVerifierReads table shake (guardPublishedRows plan read out) =
      if out.2 = publishedRowsAt plan table shake out.1 then evalVerifierReads table shake (read out.1) else none := by
  rw [guardPublishedRows, evalReadAfterDisclosurePublication]
  split
  · simp_all [eq_comm]
  · simp_all [eq_comm, evalVerifierReads, simulateQ_pure]
    rfl

theorem guardPublishedRows_accepted (plan : Out → List (List ByteArray))
    (read : Out → OracleComp VerifierReads (Option ByteArray))
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (out : Out × List (List Nat)) (message : ByteArray)
    (accepted : evalVerifierReads table shake (guardPublishedRows plan read out) = some message) :
    out.2 = publishedRowsAt plan table shake out.1 ∧ evalVerifierReads table shake (read out.1) = some message := by
  rw [guardPublishedRows_eval] at accepted
  split at accepted
  · exact ⟨‹_›, accepted⟩
  · cases accepted

/-- The guarded operation receives exactly the rows it checks when called
    by the real publication. Its result is that of the original raw read. -/
theorem guardPublishedRows_afterPublication (plan : Out → List (List ByteArray))
    (read : Out → OracleComp VerifierReads (Option ByteArray))
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (out : Out) :
    evalVerifierReads table shake (readAfterDisclosurePublication plan Prod.mk (guardPublishedRows plan read) out) =
      evalVerifierReads table shake (read out) := by
  rw [evalReadAfterDisclosurePublication, guardPublishedRows_eval]
  simp

private theorem fixedRawVerifierReads {B : Type} (table : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (P : OracleComp VerifierReads B) :
    simulateQ (Signing.Table.fixed table) (runVerifierReads shake P) = pure (evalVerifierReads table shake P) := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q next ih =>
    cases q with
    | inl k =>
      simpa [runVerifierReads, evalVerifierReads, raw, Signing.Table.fixed, simulateQ_bind, simulateQ_spec_query]
        using ih (table k)
    | inr k =>
      simpa [runVerifierReads, evalVerifierReads, simulateQ_bind, simulateQ_spec_query] using ih (shake k)

variable {G1 State Nonce : Type} {limbs L : Nat} {cfg : TransferConfig}
variable [SampleableType Nonce]

/-- Pointwise equality of the read result on the original raw output
    gives equality in the full lazy public game with its original
    physical signing log. -/
theorem mixedRandomProvisionedRead_congr_of_eval (payload : ByteArray) (issuers : Nat → Issuer BLSScalar G1 L)
    (left right : ∀ a, (issuers a).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (same : ∀ a pk n table shake raw,
      evalVerifierReads table shake (left a pk n raw) = evalVerifierReads table shake (right a pk n raw))
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (signedIndex : Fin limbs → Fin L)
    (pre : ∀ a, (issuers a).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (cache : Cache) :
    runMixedPublic (mixedRandomProvisionedRead payload issuers left width signedIndex pre wallet) cache =ᵈ
      runMixedPublic (mixedRandomProvisionedRead payload issuers right width signedIndex pre wallet) cache := by
  have onShade (sh : ByteArray → Prefix128) :
      (Prod.fst <$> runPublic (randomProvisionedRead payload issuers left width sh signedIndex pre wallet) cache) =ᵈ
        (Prod.fst <$> runPublic (randomProvisionedRead payload issuers right width sh signedIndex pre wallet) cache) := by
    apply rawRun_eq_of_fixed
    intro table
    simp only [randomProvisionedRead, provisionIssuer, enrolledReadVerifier, originalReadVerifier, simulateQ_bind,
      fixedRawVerifierReads, same]
  obtain ⟨keysLeft, lawLeft⟩ := randomProvisionedRead_lazyPublic_law payload issuers left width signedIndex pre wallet cache
  obtain ⟨keysRight, lawRight⟩ := randomProvisionedRead_lazyPublic_law payload issuers right width signedIndex pre wallet cache
  let keys := keysLeft ∪ keysRight
  have leftLaw := lawLeft keys Finset.subset_union_left
  have rightLaw := lawRight keys Finset.subset_union_right
  refine leftLaw.symm.trans (?_ : _ =ᵈ _)
  refine EvalDistEq.trans ?_ rightLaw
  simp only [runPublic_independent_prelude]
  apply _root_.EvalDistEq.bind_right
  intro ext
  exact onShade (exteriorShakeTable keys ext)

/-- The actual raw wallet and source verifier have the same acceptance
    law when the source is supplied through genuine disclosure
    publication and its reachable-row guard. -/
theorem mixedRandomProvisionedRead_guarded_publication (payload : ByteArray)
    (issuers : Nat → Issuer BLSScalar G1 L) (plan : Out → List (List ByteArray))
    (read : ∀ a, (issuers a).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (signedIndex : Fin limbs → Fin L)
    (pre : ∀ a, (issuers a).PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (cache : Cache) :
    runMixedPublic (mixedRandomProvisionedRead payload issuers
      (fun a pk n => readAfterDisclosurePublication plan Prod.mk (guardPublishedRows plan (read a pk n)))
      width signedIndex pre wallet) cache =ᵈ
    runMixedPublic (mixedRandomProvisionedRead payload issuers read width signedIndex pre wallet) cache :=
  mixedRandomProvisionedRead_congr_of_eval payload issuers _ read
    (fun a pk n => guardPublishedRows_afterPublication plan (read a pk n))
    width signedIndex pre wallet cache

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.mixedRandomProvisionedRead_guarded_publication

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.publishedRowsAt_eq_disclosedScalarsAt
