-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ShakeForkAnchor
import DeviceBinding.SharedShaAuthenticationRepresentativeCoverage

/-! # Charging a mismatched device statement at the same SHAKE bit address

The two outputs may be selected adaptively by an arbitrary computation on
the public SHA table, including an already lowered signing experiment. Only
four explicit SHA lookups are appended to that computation. Starting with an
empty table permits the entire prehistory to be charged in the prefix budget.
-/
namespace DeviceBinding.SharedShaReplay.ShakeFork
open OracleComp OracleSpec SharedShaXmd Socket CanonicalFourSlot ENNReal

private def rawRoot (key : LogicalDeviceKey) : OracleComp Raw BindingDigest := do
  let inner ← raw key.1
  raw (bindingAddress inner key.2)

private def Resident (table : Cache) (key : LogicalDeviceKey) (root : BindingDigest) : Prop :=
  ∃ inner, table key.1 = some inner ∧ table (bindingAddress inner key.2) = some root

private theorem resident_mono {table later : Cache} {key : LogicalDeviceKey} {root : BindingDigest}
    (hExt : Extends table later) (h : Resident table key root) : Resident later key root := by
  obtain ⟨inner, hInner, hRoot⟩ := h
  exact ⟨inner, hExt _ _ hInner, hExt _ _ hRoot⟩

private theorem run_bind {A B : Type} (P : OracleComp Raw A) (f : A → OracleComp Raw B) (table : Cache) :
    runPublic (P >>= f) table = runPublic P table >>= fun z => runPublic (f z.1) z.2 := by
  simp only [runPublic, simulateQ_bind, StateT.run_bind]

private theorem rawRoot_resident (key : LogicalDeviceKey) (table : Cache) (z : BindingDigest × Cache)
    (hz : z ∈ support (runPublic (rawRoot key) table)) : Resident z.2 key z.1 := by
  rw [rawRoot, run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨inner, mid⟩, first, last⟩ := hz
  exact ⟨inner, runPublic_extends _ _ _ last _ _ (runPublic_read_cell _ _ _ first),
    runPublic_read_cell _ _ _ last⟩

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

private def keyOf (parsed : ParsedBindingTail pg v) (out : Out) : LogicalDeviceKey :=
  (innerMessage pg v out, BindingTail.toBytes limbs cfg.reps (parsed.tail out))

/-- Select outputs using the same public table on which the Annex inner and
outer digests of both outputs are read. The original output pair is retained. -/
def compareRoots (parsed : ParsedBindingTail pg v) (selectPair : OracleComp Raw (Out × Out)) :
    OracleComp Raw ((Out × Out) × BindingDigest × BindingDigest) := do
  let pair ← selectPair
  let a ← rawRoot (keyOf pg v parsed pair.1)
  let b ← rawRoot (keyOf pg v parsed pair.2)
  pure (pair, a, b)

private theorem compareRoots_resident (parsed : ParsedBindingTail pg v) (selectPair : OracleComp Raw (Out × Out))
    (table : Cache) (z : ((Out × Out) × BindingDigest × BindingDigest) × Cache)
    (hz : z ∈ support (runPublic (compareRoots pg v parsed selectPair) table)) :
    Resident z.2 (keyOf pg v parsed z.1.1.1) z.1.2.1 ∧ Resident z.2 (keyOf pg v parsed z.1.1.2) z.1.2.2 := by
  rw [compareRoots, run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨pair, start⟩, _, hz⟩ := hz
  rw [run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨left, mid⟩, ha, hz⟩ := hz
  rw [run_bind, mem_support_bind_iff] at hz
  obtain ⟨⟨right, finalTable⟩, hb, hz⟩ := hz
  change z ∈ support (pure ((pair, left, right), finalTable) : ProbComp _) at hz
  rw [support_pure, Set.mem_singleton_iff] at hz
  subst z
  exact ⟨resident_mono (runPublic_extends _ mid (right, finalTable) hb) (rawRoot_resident _ _ _ ha), rawRoot_resident _ _ _ hb⟩

private theorem resident_bad (parsed : ParsedBindingTail pg v) (table : Cache) (a b : Out)
    (u w : BindingDigest) (ha : Resident table (keyOf pg v parsed a) u)
    (hb : Resident table (keyOf pg v parsed b) w) (same : u = w)
    (different : ¬ (v.device.statement a = v.device.statement b ∧ v.device.first a = v.device.first b)) :
    RepresentativeCacheCollision table := by
  obtain ⟨da, ia, oa⟩ := ha
  obtain ⟨db, ib, ob⟩ := hb
  let shaFn := fun key => (table key).getD 0
  have observed (out : Out) (inner root : BindingDigest)
      (hi : table (innerMessage pg v out) = some inner)
      (ho : table (bindingAddress inner (BindingTail.toBytes limbs cfg.reps (parsed.tail out))) = some root) :
      table (outerInput pg v shaFn parsed out) = some root := by
    simpa only [outerInput, shaFn, hi, Option.getD_some] using ho
  have aRead := observed a da u ia oa
  have bRead := observed b db w ib ob
  have roots : shaFn (outerInput pg v shaFn parsed a) = shaFn (outerInput pg v shaFn parsed b) := by
    simpa only [shaFn, aRead, bRead, Option.getD_some] using same
  rcases sameRoot_anchor_or_collision pg v shaFn parsed a b roots with agreed | h | h
  · exact (different agreed).elim
  · have eqD := h.2
    change (table (innerMessage pg v a)).getD 0 = (table (innerMessage pg v b)).getD 0 at eqD
    change table (innerMessage pg v a) = some da at ia
    change table (innerMessage pg v b) = some db at ib
    simp only [ia, ib, Option.getD_some] at eqD
    exact ⟨_, _, da, db, h.1, ia, ib, congrArg InnerDigestSigning.p256Representative eqD⟩
  · exact ⟨_, _, u, w, h.1, aRead, bRead, congrArg InnerDigestSigning.p256Representative same⟩

/-- The budget counts all raw SHA calls in the adaptive prefix, across both
passes. The factor two reuses the established P-256 representative birthday
bound, which also covers ordinary digest equality. -/
theorem mismatchedAnchors_le (parsed : ParsedBindingTail pg v) (selectPair : OracleComp Raw (Out × Out))
    (q : Nat) (budget : IsQueryBoundP selectPair rawShaQuery q) :
    Pr{let z ← runPublic (compareRoots pg v parsed selectPair) (fun _ => none)}[
      ShakeProjection.address z.1.2.1 = ShakeProjection.address z.1.2.2 ∧
      ¬ (v.device.statement z.1.1.1 = v.device.statement z.1.1.2 ∧ v.device.first z.1.1.1 = v.device.first z.1.1.2)] ≤
      (((q+4) * ((q+4)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
  have one (k : ByteArray) : IsQueryBoundP (raw k) rawShaQuery 1 :=
    (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
  have two (key : LogicalDeviceKey) : IsQueryBoundP (rawRoot key) rawShaQuery 2 :=
    isQueryBoundP_bind (one _) (fun _ _ => one _)
  have total : IsQueryBoundP (compareRoots pg v parsed selectPair) rawShaQuery (q+4) :=
    isQueryBoundP_bind budget (fun _ _ => isQueryBoundP_bind (two _) (fun _ _ =>
      isQueryBoundP_bind (m := 0) (two _) (fun _ _ => isQueryBoundP_pure _ _ _)))
  refine (prEvent_mono_of_support _ _ _ (fun z hz bad => ?_)).trans
    (ordinarySha_representative_birthday _ _ (distinctShaBudget_of_rawCount _ _ total ∅))
  obtain ⟨left, right⟩ := compareRoots_resident pg v parsed selectPair _ z hz
  exact resident_bad pg v parsed z.2 _ _ _ _ left right (ShakeProjection.address_injective bad.1) bad.2

/-- Physical instantiation. The second pass may depend on the first output,
and may use a different SHAKE table. Its unrestricted signer inherits the
original signing log. Both passes and the final address reads use one public
SHA table. The two budgets include direct SHA, XMD, and signing digests. -/
theorem signedPasses_mismatchedAnchors_le (parsed : ParsedBindingTail pg v) (secret : P256Scalar)
    (shake : ByteArray → Prefix128) (nextShake : Out → ByteArray → Prefix128)
    (first : OracleComp Client Out) (next : Out → OracleComp Client Out) (q₀ q₁ : Nat)
    (firstBound : PFunctor.FreeM.IsChargeBound first clientShaCharge q₀)
    (nextBound : ∀ a, PFunctor.FreeM.IsChargeBound (next a) clientShaCharge q₁) :
    let passes : OracleComp Raw (Out × Out) := do
      let (a, log) ← lowerRaw (compileMarked secret shake first [])
      let (b, _) ← lowerRaw (compileMarked secret (nextShake a) (next a) log)
      pure (a, b)
    Pr{let z ← runPublic (compareRoots pg v parsed passes) (fun _ => none)}[
      ShakeProjection.address z.1.2.1 = ShakeProjection.address z.1.2.2 ∧
      ¬ (v.device.statement z.1.1.1 = v.device.statement z.1.1.2 ∧ v.device.first z.1.1.1 = v.device.first z.1.1.2)] ≤
      (((q₀+q₁+4) * ((q₀+q₁+4)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
  apply mismatchedAnchors_le pg v parsed _ (q₀+q₁)
  refine isQueryBoundP_bind (compileRaw_sha_budget _ _ _ _ _ firstBound) (fun z _ => ?_)
  exact isQueryBoundP_bind (m := 0) (compileRaw_sha_budget _ _ _ _ _ (nextBound z.1))
    (fun _ _ => isQueryBoundP_pure _ _ _)

end DeviceBinding.SharedShaReplay.ShakeFork
