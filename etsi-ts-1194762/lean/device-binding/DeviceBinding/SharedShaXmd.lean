-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningTable
import DeviceBinding.ChallengeBound

/-! # Public 48-octet XMD reads one shared raw SHA table

The direct SHA callers and the three XMD requests use the same byte-addressed
port. A proposed programming operation can only extend that port's table or
agree with a prior cell. It must report a conflict if a cell is inconsistent.
-/

namespace DeviceBinding.SharedShaXmd

open OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024

abbrev Raw := Signing.Table.Spec ByteArray BindingDigest
abbrev Cache := Signing.Table.Cache ByteArray BindingDigest
abbrev Prefix128 := Fin (2 ^ 128)
abbrev Word48 := BindingDigest × Prefix128

/-- The suffix includes the single public length octet. The caller supplies
an already normalized DST of at most 255 octets. -/
def dstPrime (dst : ByteArray) : ByteArray := dst.push (UInt8.ofNat dst.size)

/-- `Z_pad || msg || I2OSP(48, 2) || I2OSP(0, 1) || DST_prime`. -/
def b0Key (msg dst : ByteArray) : ByteArray :=
  ⟨Array.replicate 64 0⟩ ++ msg ++ ⟨#[0, 48, 0]⟩ ++ dstPrime dst

private def wordBytes (seed : Nat) : ByteArray :=
  ⟨Array.ofFn fun i : Fin 32 => UInt8.ofNat (seed >>> (8 * (31 - i.val)))⟩

/-- Both block rounds use the same raw port as b0, with their round octet in
the byte address. -/
def blockKey (seed : Nat) (round : UInt8) (dst : ByteArray) : ByteArray :=
  (wordBytes seed).push round ++ dstPrime dst

/-- Encode the 48-byte output as the two concatenated fields before the
existing native scalar reduction. -/
def output (b1 b2 : BindingDigest) : Word48 := (b1,
  ⟨b2.val / 2 ^ 128, by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).2
    rw [← Nat.pow_add]
    exact b2.isLt⟩)

/-- A direct public SHA-256 query. -/
def raw (key : ByteArray) : OracleComp Raw BindingDigest := Raw.query (.inr key)

/-- Public recomputation sends the exact three raw byte addresses, including
the address derived from the XOR of b0 and b1. -/
def expand (msg dst : ByteArray) : OracleComp Raw Word48 := do
  let b0 ← raw (b0Key msg dst)
  let b1 ← raw (blockKey b0.val 1 dst)
  let b2 ← raw (blockKey (b0.val ^^^ b1.val) 2 dst)
  pure (output b1 b2)

/-- The byte-level expansion induced by a single fixed raw hash function. -/
def fixedExpand (sha : ByteArray → BindingDigest) (msg dst : ByteArray) : Word48 :=
  let b0 := sha (b0Key msg dst)
  let b1 := sha (blockKey b0.val 1 dst)
  let b2 := sha (blockKey (b0.val ^^^ b1.val) 2 dst)
  output b1 b2

theorem expand_fixed (sha : ByteArray → BindingDigest) (msg dst : ByteArray) :
    simulateQ (Signing.Table.fixed sha) (expand msg dst) = pure (fixedExpand sha msg dst) := by
  simp [expand, raw, Signing.Table.fixed, fixedExpand]

/-- Preserve old answers, including a direct query that occurred before the
expansion. Return `none` on a conflicting previous value. -/
def program (table : Cache) (key : ByteArray) (value : BindingDigest) : Option Cache :=
  match table key with
  | none => some (Function.update table key (some value))
  | some old => if old = value then some table else none

/-- Every prior raw answer remains present. -/
def Extends (original updated : Cache) : Prop :=
  ∀ key value, original key = some value → updated key = some value

theorem program_extends {table updated : Cache} {key : ByteArray} {value : BindingDigest}
    (h : program table key value = some updated) : Extends table updated := by
  intro k v he
  unfold program at h
  cases ht : table key with
  | some old =>
    by_cases hold : old = value
    · have hu : table = updated := by simpa [ht, hold] using h
      simpa only [← hu] using he
    · simp [ht, hold] at h
  | none =>
    have hu : Function.update table key (some value) = updated := by simpa [ht] using h
    have hk : k ≠ key := fun hk => by subst k; rw [ht] at he; cases he
    rw [← hu, Function.update_of_ne hk, he]

theorem program_reads {table updated : Cache} {key : ByteArray} {value : BindingDigest}
    (h : program table key value = some updated) : updated key = some value := by
  unfold program at h
  cases ht : table key with
  | some old =>
    by_cases hold : old = value
    · have hu : table = updated := by simpa [ht, hold] using h
      rw [← hu, ht, hold]
    · simp [ht, hold] at h
  | none =>
    have hu : Function.update table key (some value) = updated := by simpa [ht] using h
    rw [← hu, Function.update_self]

/-- Attempt the three raw writes in the same address order as public XMD.
This operation succeeds only when all existing cells are compatible. -/
def programExpansion (table : Cache) (msg dst : ByteArray) (b0 b1 b2 : BindingDigest) : Option Cache := do
  let t0 ← program table (b0Key msg dst) b0
  let t1 ← program t0 (blockKey b0.val 1 dst) b1
  program t1 (blockKey (b0.val ^^^ b1.val) 2 dst) b2

/-- Successful programming preserves every earlier public answer and records
all three actual raw calls. In particular any seed-dependent alias must agree
with every earlier assignment to its actual byte key. -/
theorem programExpansion_consistent {table updated : Cache} {msg dst : ByteArray} {b0 b1 b2 : BindingDigest}
    (h : programExpansion table msg dst b0 b1 b2 = some updated) :
    Extends table updated ∧ updated (b0Key msg dst) = some b0 ∧
      updated (blockKey b0.val 1 dst) = some b1 ∧
      updated (blockKey (b0.val ^^^ b1.val) 2 dst) = some b2 := by
  unfold programExpansion at h
  cases h0 : program table (b0Key msg dst) b0 with
  | none => simp [h0] at h
  | some t0 =>
    cases h1 : program t0 (blockKey b0.val 1 dst) b1 with
    | none => simp [h0, h1] at h
    | some t1 =>
      have h2 : program t1 (blockKey (b0.val ^^^ b1.val) 2 dst) b2 = some updated := by
        simpa [h0, h1] using h
      exact ⟨fun k v hv => program_extends h2 k v (program_extends h1 k v (program_extends h0 k v hv)),
        program_extends h2 _ _ (program_extends h1 _ _ (program_reads h0)),
        program_extends h2 _ _ (program_reads h1), program_reads h2⟩

/-- A successful assignment is reproduced by public computation from the raw
byte-addressed table, even when the table includes arbitrary prior queries. -/
theorem programExpansion_recomputed {table updated : Cache} {msg dst : ByteArray} {b0 b1 b2 : BindingDigest}
    (h : programExpansion table msg dst b0 b1 b2 = some updated) (fallback : BindingDigest) :
    fixedExpand (fun key => (updated key).getD fallback) msg dst = output b1 b2 := by
  obtain ⟨_, h0, h1, h2⟩ := programExpansion_consistent h
  simp only [fixedExpand, h0, h1, h2, Option.getD_some]

/-- Compare an expansion with public recomputation, using one shared raw table. -/
def checkShared (msg dst : ByteArray) : OracleComp Raw Bool := do
  let supplied ← expand msg dst
  let recomputed ← expand msg dst
  pure (supplied == recomputed)

/-- The check passes with certainty under the common lazy raw table. -/
theorem checkShared_certain (msg dst : ByteArray) :
    Pr{let b ← Signing.Table.run (fun _ => $ᵗ BindingDigest) (checkShared msg dst) (fun _ => none)}[b = true] = 1 := by
  obtain ⟨keys, hkeys⟩ := Signing.Table.finiteKeys (checkShared msg dst)
  have he := Signing.Table.fixedTable (fun _ => $ᵗ BindingDigest) (checkShared msg dst) keys 0 hkeys
  have hf (sha : ByteArray → BindingDigest) :
      simulateQ (Signing.Table.fixed sha) (checkShared msg dst) = pure true := by
    simp only [checkShared, simulateQ_bind, expand_fixed, pure_bind, simulateQ_pure, beq_self_eq_true]
  rw [← he.prEvent_eq (· = true)]
  simp only [hf]
  exact (OracleComp.EvalDistEq.bind_const _ _).prEvent_eq (· = true) |>.trans (by simp)

/-- With an independent ideal 48-byte output, the same comparison succeeds
with probability `2⁻³⁸⁴`, regardless of the raw table's distribution. -/
theorem checkIndependent_probability (recomputed : ProbComp Word48) :
    Pr{let r ← (do let recomputed ← recomputed; let supplied ← $ᵗ Word48; pure (supplied, recomputed))}[r.1 = r.2] = ((2 : ℝ≥0∞) ^ 384)⁻¹ := by
  rw [prEvent_bind_eq_sum_fintype]
  have hmass : (∑ a : Word48, Pr{let r ← recomputed}[r = a]) = 1 := by
    have h : Pr{let _ ← (recomputed >>= fun _ => (pure () : ProbComp Unit))}[True] = 1 := by simp
    rw [prEvent_bind_eq_sum_fintype] at h
    simpa using h
  simp only [prEvent_norm, SampleableType.prEvent_uniformSample_eq_singleton,
    ← Finset.sum_mul, hmass, one_mul, Fintype.card_prod, Fintype.card_fin]
  rw [← Nat.pow_add, Nat.cast_pow]
  rfl

end DeviceBinding.SharedShaXmd
