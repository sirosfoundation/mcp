-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaAuthenticationSchedule
import DeviceBinding.SharedShaDirectRoles

namespace DeviceBinding.SharedShaReplay.JointRouter
open OracleComp OracleSpec SharedShaXmd

/-- Physical addresses that can serve as anchors for the registered target table. -/
def RegisteredAnchor (limbs reps : Nat) (key : ByteArray) : Prop :=
  (∃ role : DirectRole limbs reps, key = directAddress role) ∨
    ∃ dst msg, readAuthenticationB0 key = some (dst, msg)

theorem registeredAnchor_direct {limbs reps : Nat} (role : DirectRole limbs reps) :
    RegisteredAnchor limbs reps (directAddress role) := Or.inl ⟨role, rfl⟩

theorem registeredAnchor_b0 {limbs reps : Nat} {msg dst : ByteArray} (known : dst ∈ publicXmdTags) :
    RegisteredAnchor limbs reps (b0Key msg dst) :=
  Or.inr ⟨dst, msg, (readAuthenticationB0_spec _ _ _).mpr ⟨known, rfl⟩⟩

private theorem registeredTag_normalized {dst : ByteArray} (known : dst ∈ publicXmdTags) : dst.size < 256 := by
  rcases List.mem_append.mp known with scalar | field <;>
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ‹_› <;> fin_cases i <;> decide

private theorem registeredAnchor_not_block {limbs reps : Nat} {other dst : ByteArray}
    (anchor : RegisteredAnchor limbs reps other) (known : dst ∈ publicXmdTags) (seed : Nat) (round : UInt8) :
    other ≠ blockKey seed round dst := by
  rcases anchor with ⟨role, rfl⟩ | ⟨otherDst, otherMsg, classified⟩
  · exact directAddress_not_block role seed round dst known
  · obtain ⟨otherKnown, rfl⟩ := (readAuthenticationB0_spec other otherDst otherMsg).mp classified
    exact b0Key_ne_blockKey_normalized otherMsg otherDst dst seed round
      (registeredTag_normalized otherKnown) (registeredTag_normalized known)

private theorem rawQuery_other (t : Raw.Domain) {table : Cache} {other : ByteArray}
    (different : match t with | .inl _ => True | .inr key => other ≠ key)
    {z : Raw.Range t × Cache} (hit : z ∈ support (runPublic (Raw.query t) table)) :
    z.2 other = table other := by
  simp only [runPublic, simulateQ_spec_query] at hit
  cases t with
  | inl n =>
    change z ∈ support ((fun a => (a, table)) <$> (liftM (unifSpec.query n) : ProbComp (Fin (n + 1)))) at hit
    rw [support_map] at hit
    obtain ⟨_, _, rfl⟩ := hit
    rfl
  | inr key =>
    cases cell : table key with
    | some value =>
      obtain rfl : z = (value, table) := by simpa [Signing.Table.impl, StateT.run, cell] using hit
      rfl
    | none =>
      simp [Signing.Table.impl, StateT.run, cell] at hit
      obtain ⟨value, _, rfl⟩ := hit
      exact Function.update_of_ne different (some value) table

/-- Private draws preserve every physical cell, and raw reads preserve every other one. -/
theorem directStep_other (t : Raw.Domain) {table : Cache} {other : ByteArray}
    (different : match t with | .inl _ => True | .inr key => other ≠ key)
    {z : Option (Raw.Range t) × Cache} (hit : z ∈ support (directStep t table)) :
    z.2 other = table other := by
  rw [directStep, support_map] at hit
  obtain ⟨r, hr, rfl⟩ := hit
  exact rawQuery_other t different hr

private theorem readExpanded_other {key other : ByteArray} (different : other ≠ key)
    {expansion : ExpansionResult} {z : Option BindingDigest × Cache}
    (hit : z ∈ support (readExpanded key expansion)) : z.2 other = expansion.2 other := by
  cases result : expansion.1 with
  | none =>
    obtain rfl : z = (none, expansion.2) := by simpa [readExpanded, result] using hit
    rfl
  | some word =>
    exact directStep_other (.inr key) different (by simpa only [readExpanded, result] using hit)

private theorem programExpansion_other {table updated : Cache} {msg dst other : ByteArray}
    {b0 b1 b2 : BindingDigest} (different : other ≠ b0Key msg dst)
    (blocks : ∀ seed round, other ≠ blockKey seed round dst)
    (writes : programExpansion table msg dst b0 b1 b2 = some updated) : updated other = table other := by
  obtain ⟨t0, h0, rest⟩ := Option.bind_eq_some_iff.mp writes
  obtain ⟨t1, h1, h2⟩ := Option.bind_eq_some_iff.mp rest
  rw [program_other h2 (blocks _ _), program_other h1 (blocks _ _), program_other h0 different]

private theorem programTarget_other {table : Cache} {msg dst other : ByteArray} {target : Word48}
    {result : ExpansionResult} (different : other ≠ b0Key msg dst)
    (blocks : ∀ seed round, other ≠ blockKey seed round dst)
    (hit : result ∈ support (programTarget table msg dst target)) : result.2 other = table other := by
  rw [programTarget, support_map] at hit
  obtain ⟨_, _, rfl⟩ := hit
  dsimp only
  unfold programmedWith
  split
  · next updated writes => exact programExpansion_other different blocks writes
  · rfl

private theorem lazyExpansion_other {table : Cache} {msg dst other : ByteArray} {result : ExpansionResult}
    (different : other ≠ b0Key msg dst) (blocks : ∀ seed round, other ≠ blockKey seed round dst)
    (hit : result ∈ support (lazyExpansion table msg dst)) : result.2 other = table other := by
  rw [lazyExpansion, support_map] at hit
  obtain ⟨expanded, expandedHit, rfl⟩ := hit
  simp only [expand, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure] at expandedHit
  obtain ⟨b0, h0, rest⟩ := (mem_support_bind_iff _ _ _).mp expandedHit
  obtain ⟨b1, h1, rest⟩ := (mem_support_bind_iff _ _ _).mp rest
  obtain ⟨b2, h2, last⟩ := (mem_support_bind_iff _ _ _).mp rest
  simp only [support_pure, Set.mem_singleton_iff] at last
  subst expanded
  have cell0 := rawQuery_other (.inr (b0Key msg dst)) different h0
  have cell1 := rawQuery_other (.inr (blockKey b0.1.val 1 dst)) (blocks _ _) h1
  have cell2 := rawQuery_other (.inr (blockKey (b0.1.val ^^^ b1.1.val) 2 dst)) (blocks _ _) h2
  exact cell2.trans (cell1.trans cell0)

/-- A programmed XMD read preserves the exact optional value at every other registered anchor. -/
theorem programTarget_readExpanded_other {limbs reps : Nat} {table : Cache} {msg dst key other : ByteArray}
    {target : Word48} {z : Option BindingDigest × Cache} (anchor : RegisteredAnchor limbs reps other)
    (classified : readAuthenticationB0 key = some (dst, msg)) (different : other ≠ key)
    (hit : z ∈ support (programTarget table msg dst target >>= readExpanded key)) : z.2 other = table other := by
  obtain ⟨known, rfl⟩ := (readAuthenticationB0_spec key dst msg).mp classified
  obtain ⟨result, programHit, readHit⟩ := (mem_support_bind_iff _ _ _).mp hit
  exact (readExpanded_other different readHit).trans
    (programTarget_other different (registeredAnchor_not_block anchor known) programHit)

/-- A lazy XMD read preserves the exact optional value at every other registered anchor. -/
theorem lazyExpansion_readExpanded_other {limbs reps : Nat} {table : Cache} {msg dst key other : ByteArray}
    {z : Option BindingDigest × Cache} (anchor : RegisteredAnchor limbs reps other)
    (classified : readAuthenticationB0 key = some (dst, msg)) (different : other ≠ key)
    (hit : z ∈ support (lazyExpansion table msg dst >>= readExpanded key)) : z.2 other = table other := by
  obtain ⟨known, rfl⟩ := (readAuthenticationB0_spec key dst msg).mp classified
  obtain ⟨result, expansionHit, readHit⟩ := (mem_support_bind_iff _ _ _).mp hit
  exact (readExpanded_other different readHit).trans
    (lazyExpansion_other different (registeredAnchor_not_block anchor known) expansionHit)

end DeviceBinding.SharedShaReplay.JointRouter
