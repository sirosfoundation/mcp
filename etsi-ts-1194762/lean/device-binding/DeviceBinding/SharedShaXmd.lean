-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningTable
import DeviceBinding.ChallengeProjection

/-! # Public 48-octet XMD reads one shared raw SHA table

The direct SHA callers and the three XMD requests use the same byte-addressed
port. A proposed programming operation can only extend that port's table or
agree with a prior cell. It must report a conflict if a cell is inconsistent.
-/

namespace DeviceBinding.SharedShaXmd

open OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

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

private theorem wordBytes_size (seed : Nat) : (wordBytes seed).size = 32 := by
  simp [wordBytes, ByteArray.size]

@[simp] theorem b0Key_size (msg dst : ByteArray) : (b0Key msg dst).size = 68 + msg.size + dst.size := by
  simp only [b0Key, dstPrime, ByteArray.size_append, ByteArray.size_push]
  change 64 + msg.size + 3 + (dst.size + 1) = _
  omega

@[simp] theorem blockKey_size (seed : Nat) (round : UInt8) (dst : ByteArray) :
    (blockKey seed round dst).size = 34 + dst.size := by
  simp only [blockKey, dstPrime, ByteArray.size_append, ByteArray.size_push, wordBytes_size]
  omega

private theorem wordBytes_inj_of_lt {x y : ℕ} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256)
    (h : wordBytes x = wordBytes y) : x = y := by
  have hw : (fun j : Fin 32 => UInt8.ofNat (x >>> (8 * (31 - j.val)))) =
      (fun j : Fin 32 => UInt8.ofNat (y >>> (8 * (31 - j.val)))) := by
    apply List.ofFn_injective
    simpa only [wordBytes, Array.toList_ofFn] using congrArg (fun w : ByteArray => w.data.toList) h
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 256
  · let j : Fin 32 := ⟨31 - i / 8, by omega⟩
    have hb := congrArg (fun f : Fin 32 → UInt8 => ((f j).toNat).testBit (i % 8)) hw
    have hmod : i % 8 < 8 := Nat.mod_lt _ (by decide)
    have hej : 8 * (31 - j.val) + i % 8 = i := by simp only [j]; omega
    simpa only [UInt8.toNat_ofNat', Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      hej, hmod, decide_true, Bool.true_and] using hb
  · have hpow : 2 ^ 256 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (hx.trans_le hpow), Nat.testBit_lt_two_pow (hy.trans_le hpow)]

private theorem blockKey_seed_inj {x y : ℕ} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256)
    {round : UInt8} {dst : ByteArray} (h : blockKey x round dst = blockKey y round dst) : x = y := by
  have hp : (wordBytes x).push round = (wordBytes y).push round :=
    (ByteArray.append_left_inj (dstPrime dst)).mp h
  have he : (wordBytes x).data.push round = (wordBytes y).data.push round := congrArg ByteArray.data hp
  exact wordBytes_inj_of_lt hx hy (congrArg ByteArray.mk (Array.push_inj_left.mp he))

/-- For a fixed round and DST, each digest selects a different physical byte address. -/
theorem blockKey_digest_injective (round : UInt8) (dst : ByteArray) :
    Function.Injective (fun b : BindingDigest => blockKey b.val round dst) := by
  intro x y he
  exact Fin.ext (blockKey_seed_inj x.isLt y.isLt he)

/-- Fixing the first output block still leaves the round-two address injective in b0. -/
theorem blockKey_digest_xor_injective (b1 : BindingDigest) (dst : ByteArray) :
    Function.Injective (fun b0 : BindingDigest => blockKey (b0.val ^^^ b1.val) 2 dst) := by
  intro x y he
  have h := blockKey_seed_inj (Nat.xor_lt_two_pow x.isLt b1.isLt)
    (Nat.xor_lt_two_pow y.isLt b1.isLt) he
  have heq := congrArg (fun b : ℕ => b ^^^ b1.val) h
  exact Fin.ext (by simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using heq)

private theorem seedRoundByte (seedBytes : ByteArray) (round : UInt8) (hs : seedBytes.size = 32) :
    (seedBytes.push round)[32]! = round := by
  calc (seedBytes.push round)[32]! = (seedBytes.push round)[seedBytes.size]! :=
        congrArg (fun n : Nat => (seedBytes.push round)[n]!) hs.symm
    _ = round := ByteArray.getElem!_push_eq seedBytes round

/-- The different round bytes separate the two digest-seeded XMD roles
regardless of their deterministic seeds and normalized DSTs. -/
theorem blockKeys_round_ne (b1 b2 : Nat) (dst1 dst2 : ByteArray) : blockKey b1 1 dst1 ≠ blockKey b2 2 dst2 := by
  intro he
  have hs : ((wordBytes b1).push 1).size = ((wordBytes b2).push 2).size := by
    simp only [ByteArray.size_push, wordBytes_size]
  unfold blockKey at he
  have hseed := ((ByteArray.append_eq_append_iff_of_size_eq_left hs).mp he).1
  have h := congrArg (fun key : ByteArray => key[32]!) hseed
  rw [seedRoundByte _ _ (wordBytes_size b1), seedRoundByte _ _ (wordBytes_size b2)] at h
  exact (by decide : (1 : UInt8) ≠ 2) h

/-- With one DST, the b0 frame retains the exact input message. -/
theorem b0Key_injective (dst : ByteArray) : Function.Injective (fun msg => b0Key msg dst) := by
  intro a b h
  simp only [b0Key, ByteArray.append_left_inj, ByteArray.append_right_inj] at h
  exact h

/-- The fixed-DST first call and digest-seeded block calls cannot alias even
before observing their answers. -/
theorem b0Key_ne_blockKey (msg dst : ByteArray) (seed : Nat) (round : UInt8) :
    b0Key msg dst ≠ blockKey seed round dst := by
  intro h
  have hs := congrArg ByteArray.size h
  rw [b0Key_size, blockKey_size] at hs
  omega

private def last (bytes : ByteArray) : UInt8 := bytes[bytes.size - 1]!

private theorem last_concatDst (pre dst : ByteArray) : last (pre ++ dstPrime dst) = UInt8.ofNat dst.size := by
  have atIdx : (pre ++ dstPrime dst).size - 1 = pre.size + dst.size := by
    simp only [dstPrime, ByteArray.size_append, ByteArray.size_push]
    omega
  have hi : pre.size + dst.size < (pre ++ dstPrime dst).size := by
    simp only [dstPrime, ByteArray.size_append, ByteArray.size_push]
    omega
  have hd : dst.size < (dstPrime dst).size := by simp [dstPrime, ByteArray.size_push]
  unfold last
  rw [atIdx, getElem!_pos (pre ++ dstPrime dst) (pre.size + dst.size) hi]
  rw [ByteArray.getElem_append_right (Nat.le_add_right pre.size dst.size)]
  have hidx : pre.size + dst.size - pre.size < (dstPrime dst).size := by
    rw [Nat.add_sub_cancel_left]
    exact hd
  rw [← getElem!_pos (dstPrime dst) (pre.size + dst.size - pre.size) hidx, Nat.add_sub_cancel_left]
  exact ByteArray.getElem!_push_eq _ _

/-- Normalized DSTs may differ across roles. Equality of raw byte keys would
first imply equality of their true DST lengths, and the frame widths then
separate a b0 call from either seeded block round. -/
theorem b0Key_ne_blockKey_normalized (msg dst0 dst : ByteArray) (seed : Nat) (round : UInt8)
    (h0 : dst0.size < 256) (hd : dst.size < 256) : b0Key msg dst0 ≠ blockKey seed round dst := by
  intro h
  have hDst := congrArg last h
  unfold b0Key blockKey at hDst
  rw [last_concatDst, last_concatDst] at hDst
  have hSize := congrArg UInt8.toNat hDst
  rw [UInt8.toNat_ofNat_of_lt' h0, UInt8.toNat_ofNat_of_lt' hd] at hSize
  have hKey := congrArg ByteArray.size h
  rw [b0Key_size, blockKey_size] at hKey
  omega

/-- Encode the 48-byte output as the two concatenated fields before the
existing native scalar reduction. -/
def output (b1 b2 : BindingDigest) : Word48 := (b1,
  ⟨b2.val / 2 ^ 128, by
    apply (Nat.div_lt_iff_lt_mul (by positivity)).2
    rw [← Nat.pow_add]
    exact b2.isLt⟩)

/-- The native 384-bit XMD word concatenates the full first digest and the
most significant 128 bits of the second digest. -/
def toFieldWord : Word48 ≃ FieldWord := (splitRawWord 256 (by decide)).symm

theorem toFieldWord_output_val (b1 b2 : BindingDigest) :
    (toFieldWord (output b1 b2)).val = b1.val * 2 ^ 128 + b2.val / 2 ^ 128 := by
  change b2.val / 2 ^ 128 + 2 ^ 128 * b1.val = _
  ac_rfl

/-- A direct public SHA-256 query. -/
def raw (key : ByteArray) : OracleComp Raw BindingDigest := Raw.query (.inr key)

/-- Public recomputation sends the exact three raw byte addresses, including
the address derived from the XOR of b0 and b1. -/
def expand (msg dst : ByteArray) : OracleComp Raw Word48 := do
  let b0 ← raw (b0Key msg dst)
  let b1 ← raw (blockKey b0.val 1 dst)
  let b2 ← raw (blockKey (b0.val ^^^ b1.val) 2 dst)
  pure (output b1 b2)

/-- The same expansion at the existing native scalar and challenge interface. -/
def nativeExpand (msg dst : ByteArray) : OracleComp Raw FieldWord := toFieldWord <$> expand msg dst

/-- The byte-level expansion induced by a single fixed raw hash function. -/
def fixedExpand (sha : ByteArray → BindingDigest) (msg dst : ByteArray) : Word48 :=
  let b0 := sha (b0Key msg dst)
  let b1 := sha (blockKey b0.val 1 dst)
  let b2 := sha (blockKey (b0.val ^^^ b1.val) 2 dst)
  output b1 b2

theorem expand_fixed (sha : ByteArray → BindingDigest) (msg dst : ByteArray) :
    simulateQ (Signing.Table.fixed sha) (expand msg dst) = pure (fixedExpand sha msg dst) := by
  simp [expand, raw, Signing.Table.fixed, fixedExpand]

theorem nativeExpand_fixed (sha : ByteArray → BindingDigest) (msg dst : ByteArray) :
    simulateQ (Signing.Table.fixed sha) (nativeExpand msg dst) =
      pure (toFieldWord (fixedExpand sha msg dst)) := by
  simp only [nativeExpand, simulateQ_map, expand_fixed, map_pure]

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

private def compatible (table : Cache) (key : ByteArray) (value : BindingDigest) : Prop :=
  ∀ old, table key = some old → old = value

private theorem program_compatible (table : Cache) (key : ByteArray) (value : BindingDigest) :
    (∃ updated, program table key value = some updated) ↔ compatible table key value := by
  cases h : table key with
  | none => simp [program, compatible, h]
  | some old => by_cases hv : old = value <;> simp [program, compatible, h, hv]

/-- A guarded write preserves every other raw cell. -/
theorem program_other {table updated : Cache} {key other : ByteArray} {value : BindingDigest}
    (h : program table key value = some updated) (hne : other ≠ key) : updated other = table other := by
  unfold program at h
  cases ht : table key with
  | none =>
    have he : Function.update table key (some value) = updated := by simpa [ht] using h
    rw [← he, Function.update_of_ne hne]
  | some old =>
    by_cases hold : old = value
    · have he : table = updated := by simpa [ht, hold] using h
      rw [← he]
    · simp [ht, hold] at h

/-- The guarded writes succeed exactly when the three existing cells agree
with every proposed digest. Pairwise framing separation rules out a conflict
between writes in the same expansion. -/
theorem programExpansion_succeeds_iff (table : Cache) (msg dst : ByteArray) (b0 b1 b2 : BindingDigest) :
    (∃ updated, programExpansion table msg dst b0 b1 b2 = some updated) ↔
      (∀ old, table (b0Key msg dst) = some old → old = b0) ∧
      (∀ old, table (blockKey b0.val 1 dst) = some old → old = b1) ∧
      (∀ old, table (blockKey (b0.val ^^^ b1.val) 2 dst) = some old → old = b2) := by
  constructor
  · rintro ⟨updated, h⟩
    obtain ⟨hExtends, h0, h1, h2⟩ := programExpansion_consistent h
    exact ⟨fun old hv => Option.some.inj ((hExtends _ _ hv).symm.trans h0),
      fun old hv => Option.some.inj ((hExtends _ _ hv).symm.trans h1),
      fun old hv => Option.some.inj ((hExtends _ _ hv).symm.trans h2)⟩
  · rintro ⟨h0, h1, h2⟩
    obtain ⟨t0, ht0⟩ := (program_compatible _ _ _).mpr h0
    have hb1 := program_other ht0 (b0Key_ne_blockKey msg dst b0.val 1).symm
    have hb2 := program_other ht0 (b0Key_ne_blockKey msg dst (b0.val ^^^ b1.val) 2).symm
    obtain ⟨t1, ht1⟩ := (program_compatible t0 (blockKey b0.val 1 dst) b1).mpr (by
      unfold compatible
      rw [hb1]
      exact h1)
    have hb2' := program_other ht1 (blockKeys_round_ne b0.val (b0.val ^^^ b1.val) dst dst).symm
    obtain ⟨t2, ht2⟩ := (program_compatible t1 (blockKey (b0.val ^^^ b1.val) 2 dst) b2).mpr (by
      unfold compatible
      rw [hb2', hb2]
      exact h2)
    exact ⟨t2, by simp [programExpansion, ht0, ht1, ht2]⟩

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
