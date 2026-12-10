-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPrefixBudget
import DeviceBinding.SharedShaDirectReader

/-! # A prefix digest target cannot bias a fresh SHA answer -/

namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec ENNReal SharedShaReplay SharedShaXmd
open SharedShaReplay.AuxiliaryCommon AuxiliaryXmd

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

/-- A target from the fixed pre-nonce trace now appears at a SHA cell which
was empty at the cut. The post-nonce client can choose that cell adaptively. -/
def NewPrefixDigest (before after : Cache) (targets : Finset BindingDigest) : Prop :=
  ∃ k d, before k = none ∧ after k = some d ∧ d ∈ targets

private theorem newPrefixDigest_stays_clean (before table : Cache) (targets : Finset BindingDigest)
    (clean : ¬ NewPrefixDigest before table targets) (k : ByteArray) (d : BindingDigest)
    (outside : d ∉ targets) : ¬ NewPrefixDigest before (Function.update table k (some d)) targets := by
  rintro ⟨key, value, prior, filled, wanted⟩
  by_cases eq : key = k
  · subst key
    rw [Function.update_self, Option.some.injEq] at filled
    subst value
    exact outside wanted
  · exact clean ⟨key, value, prior, by simpa only [Function.update_of_ne eq] using filled, wanted⟩

private theorem rawBind {A B : Type} (P : OracleComp Raw A)
    (next : A → OracleComp Raw B) (table : Cache) :
    runPublic (P >>= next) table = runPublic P table >>= fun z => runPublic (next z.1) z.2 := by
  simp only [runPublic, simulateQ_bind, StateT.run_bind]

private theorem rawAdded (table : Cache) (k : ByteArray) (missing : table k = none) :
    runPublic (raw k) table =
      (fun d => (d, Function.update table k (some d))) <$> ($ᵗ BindingDigest) := by
  simp only [raw, runPublic, simulateQ_spec_query, Signing.Table.impl, StateT.run, missing]
  rfl

private theorem rawHeld (table : Cache) (k : ByteArray) (d : BindingDigest) (held : table k = some d) :
    runPublic (raw k) table = pure (d, table) := by
  simp [raw, runPublic, Signing.Table.impl, StateT.run, held]

/-- At any one fresh SHA-256 lookup, a previously determined set of digest
values has mass equal to its size divided by the full 256-bit alphabet. -/
theorem uniformPrefixDigest_mass (targets : Finset BindingDigest) :
    Pr{let d ← $ᵗ BindingDigest}[d ∈ targets] =
      (targets.card : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞) := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]

private theorem newPrefixDigest_from {A : Type} (P : OracleComp Raw A) (q : Nat)
    (budget : IsQueryBoundP P rawShaQuery q) (before table : Cache) (targets : Finset BindingDigest)
    (clean : ¬ NewPrefixDigest before table targets) :
    Pr{let z ← runPublic P table}[NewPrefixDigest before z.2 targets] ≤
      (q : ℝ≥0∞) * ((targets.card : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
  classical
  induction P using OracleComp.inductionOn generalizing q table with
  | pure a => simp [runPublic, clean]
  | query_bind t next ih =>
    rw [isQueryBoundP_query_bind_iff] at budget
    rw [rawBind]
    rcases t with n | k
    · have coin : runPublic (Raw.query (.inl n) : OracleComp Raw (Fin (n + 1))) table =
          (fun r => (r, table)) <$> (unifSpec.query n : ProbComp (Fin (n + 1))) := rfl
      rw [coin, bind_map_left]
      apply prEvent_bind_le_of_forall_le
      intro r
      exact ih r q (budget.2 r) table clean
    · change Pr{let z ← runPublic (raw k) table >>= fun d => runPublic (next d.1) d.2}[
        NewPrefixDigest before z.2 targets] ≤ _
      have positive : 0 < q := budget.1.resolve_left (by simp [rawShaQuery])
      have remainder (d : BindingDigest) : IsQueryBoundP (next d) rawShaQuery (q - 1) :=
        budget.2 d
      cases present : table k with
      | some d =>
        rw [rawHeld table k d present, pure_bind]
        exact (ih d (q - 1) (remainder d) table clean).trans
          (mul_le_mul' (Nat.cast_le.mpr (Nat.sub_le _ _)) le_rfl)
      | none =>
        rw [rawAdded table k present, bind_map_left]
        have rest (d : BindingDigest) (_ : d ∈ support ($ᵗ BindingDigest)) (outside : d ∉ targets) :
            Pr{let z ← runPublic (next d) (Function.update table k (some d))}[
              NewPrefixDigest before z.2 targets] ≤
              ((q - 1 : Nat) : ℝ≥0∞) * ((targets.card : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) :=
          ih d (q - 1) (remainder d) _ (newPrefixDigest_stays_clean before table targets clean k d outside)
        refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun d => d ∈ targets) _ rest).trans_eq ?_
        rw [uniformPrefixDigest_mass]
        let cost := (targets.card : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)
        change cost + ((q - 1 : Nat) : ℝ≥0∞) * cost = (q : ℝ≥0∞) * cost
        calc
          _ = (1 + ((q - 1 : Nat) : ℝ≥0∞)) * cost := by rw [add_mul, one_mul]
          _ = _ := by
            congr 1
            exact_mod_cast (show 1 + (q - 1) = q by omega)

/-- Only post-cut reads of genuinely fresh cells can add a new digest.
All earlier table values may be arbitrary and the continuation may adapt
every public address to its previous replies. -/
theorem newPrefixDigest_le {A : Type} (P : OracleComp Raw A) (q : Nat)
    (budget : IsQueryBoundP P rawShaQuery q) (before : Cache) (targets : Finset BindingDigest) :
    Pr{let z ← runPublic P before}[NewPrefixDigest before z.2 targets] ≤
      (q : ℝ≥0∞) * ((targets.card : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
  apply newPrefixDigest_from P q budget before before targets
  rintro ⟨k, d, miss, hit, _⟩
  rw [miss] at hit
  cases hit

private def digestCandidates (limbs reps : Nat) : PrefixHashRead → List BindingDigest
  | .sha k _ => (readFirst bbsTag k).toList ++ ((readBinding limbs reps k).map Prod.fst).toList
  | .shake k _ => (ShakeProjection.readAddress k).toList

/-- Candidate BBS seeds, device inner digests, and SHAKE roots are decoded
from the actual pinned physical addresses. Every prefix read contributes
at most two candidates, including when a physical role may be ambiguous. -/
def prefixDigestTargets (limbs reps : Nat) (reads : List PrefixHashRead) : Finset BindingDigest :=
  (reads.flatMap (digestCandidates limbs reps)).toFinset

private theorem digestCandidates_length (limbs reps : Nat) (cell : PrefixHashRead) :
    (digestCandidates limbs reps cell).length ≤ 2 := by
  have optional (p : Option BindingDigest) : p.toList.length ≤ 1 := by cases p <;> simp
  cases cell with
  | sha k _ =>
    simp only [digestCandidates, List.length_append]
    have a := optional (readFirst bbsTag k)
    have b := optional ((readBinding limbs reps k).map Prod.fst)
    omega
  | shake k _ => exact (optional (ShakeProjection.readAddress k)).trans (by decide)

theorem prefixDigestTargets_card (limbs reps : Nat) (reads : List PrefixHashRead) :
    (prefixDigestTargets limbs reps reads).card ≤ 2 * reads.length := by
  refine (List.toFinset_card_le _).trans ?_
  induction reads with
  | nil => simp
  | cons k ks ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have one := digestCandidates_length limbs reps k
    omega

private theorem digestTarget_of_mem {limbs reps : Nat} {reads : List PrefixHashRead}
    {cell : PrefixHashRead} {digest : BindingDigest} (h : cell ∈ reads)
    (decoded : digest ∈ digestCandidates limbs reps cell) :
    digest ∈ prefixDigestTargets limbs reps reads := by
  exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨cell, h, decoded⟩)

/-- An already pinned BBS replacement coordinate comes from either a
pre-nonce BBS preimage itself or a new answer equal to a decoded old seed. -/
theorem bbsFirstPin_split (limbs reps : Nat) (reads : List PrefixHashRead) (after : Cache)
    (payload : ByteArray) (seed word : BindingDigest) (seedRead : after (b0Key payload bbsTag) = some seed)
    (pinned : PrefixHashRead.bbsFirstAt reads seed = some word) :
    (∃ digest, .sha (b0Key payload bbsTag) digest ∈ reads) ∨
      NewPrefixDigest (fun k => PrefixHashRead.shaAt k reads) after (prefixDigestTargets limbs reps reads) := by
  cases prior : PrefixHashRead.shaAt (b0Key payload bbsTag) reads with
  | some d => exact Or.inl ⟨d, PrefixHashRead.shaAt_mem prior⟩
  | none =>
    have pin := PrefixHashRead.shaAt_mem pinned
    have decoded := (readFirst_spec bbsTag (blockKey seed.val 1 bbsTag) seed).mpr rfl
    refine Or.inr ⟨_, seed, prior, seedRead, digestTarget_of_mem pin ?_⟩
    simp [digestCandidates, decoded]

/-- The native SHAKE pin can already hold only if the raw signing message
was queried before the nonce, its new inner SHA answer hit a prefix binding
preimage, or its new binding SHA answer hit a prefix SHAKE address. -/
theorem shakeRootPin_split (limbs reps : Nat) (reads : List PrefixHashRead) (after : Cache)
    (message : ByteArray) (tail : BindingTail limbs reps) (inner root : BindingDigest) (word : Prefix128)
    (innerRead : after message = some inner)
    (outerRead : after (bindingAddress inner (BindingTail.toBytes limbs reps tail)) = some root)
    (pinned : PrefixHashRead.shakeRootAt reads root = some word) :
    (∃ digest, .sha message digest ∈ reads) ∨
      NewPrefixDigest (fun k => PrefixHashRead.shaAt k reads) after (prefixDigestTargets limbs reps reads) := by
  let outer := bindingAddress inner (BindingTail.toBytes limbs reps tail)
  let prior := fun k => PrefixHashRead.shaAt k reads
  cases hasOuter : prior outer with
  | none =>
    have pin := PrefixHashRead.shakeAt_mem pinned
    exact Or.inr ⟨outer, root, hasOuter, outerRead, digestTarget_of_mem pin (by simp [digestCandidates])⟩
  | some d =>
    cases hasInner : prior message with
    | some priorReply => exact Or.inl ⟨priorReply, PrefixHashRead.shaAt_mem hasInner⟩
    | none =>
      have pin := PrefixHashRead.shaAt_mem hasOuter
      have decoded := (readBinding_spec outer inner tail).mpr rfl
      refine Or.inr ⟨message, inner, hasInner, innerRead, digestTarget_of_mem pin ?_⟩
      simp [digestCandidates, decoded]

end DeviceBinding.AnonymousEnrollment
