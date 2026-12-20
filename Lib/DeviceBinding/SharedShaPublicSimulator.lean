-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaAddressReader

/-! # Eager public expansion preserves every SHA client's observations

Reading the two XMD continuation blocks early changes private cache occupancy.
Public observations, including later adaptive reads of those cells, have exactly
the same law. This step has no query or collision loss.
-/

namespace DeviceBinding.SharedShaXmd
open OracleComp OracleSpec

/-- The classifier returns the normalized DST and input message. Early reads
are observationally inert even on unclassified application-specific tags. -/
def eagerReadWith (classify : ByteArray → Option (ByteArray × ByteArray))
    (key : ByteArray) : OracleComp Raw BindingDigest := do
  match classify key with
  | none => raw key
  | some (dst, msg) =>
    let _ ← expand msg dst
    raw key

def eagerImplWith (classify : ByteArray → Option (ByteArray × ByteArray)) :
    QueryImpl Raw (OracleComp Raw) := fun t => match t with
  | .inl n => Raw.query (.inl n)
  | .inr key => eagerReadWith classify key

def scalarB0Fields (key : ByteArray) : Option (ByteArray × ByteArray) :=
  (readRegisteredB0 key).map fun (slot, msg) => (mixedScalarDST slot, msg)

abbrev eagerRead := eagerReadWith scalarB0Fields
abbrev eagerImpl := eagerImplWith scalarB0Fields

@[simp] theorem eagerReadWith_fixed (classify : ByteArray → Option (ByteArray × ByteArray))
    (sha : ByteArray → BindingDigest) (key : ByteArray) :
    simulateQ (Signing.Table.fixed sha) (eagerReadWith classify key) = pure (sha key) := by
  cases h : classify key with
  | none => simp [eagerReadWith, h, raw, Signing.Table.fixed]
  | some pair =>
    rcases pair with ⟨dst, msg⟩
    simp [eagerReadWith, h, expand_fixed, raw, Signing.Table.fixed]

/-- Every public continuation receives the same answers for every fixed
hash function, with its ordinary private random choices preserved. -/
theorem eagerClientWith_fixed {A : Type} (classify : ByteArray → Option (ByteArray × ByteArray))
    (sha : ByteArray → BindingDigest) (P : OracleComp Raw A) :
    simulateQ (Signing.Table.fixed sha) (simulateQ (eagerImplWith classify) P) =
      simulateQ (Signing.Table.fixed sha) P := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, ih]
    cases t with
    | inl n => rfl
    | inr key =>
      rw [show eagerImplWith classify (.inr key) = eagerReadWith classify key from rfl, eagerReadWith_fixed]
      rfl

private theorem extendKeyCover {A : Type} (P : OracleComp Raw A) (small big : List ByteArray)
    (h : IsQueryBoundP P (fun t => Signing.Table.outside small t = true) 0)
    (sub : small ⊆ big) : IsQueryBoundP P (fun t => Signing.Table.outside big t = true) 0 := by
  refine IsQueryBoundP.of_imp (fun t ht => ?_) h
  cases t with
  | inl n => simp [Signing.Table.outside] at ht
  | inr key =>
    simp only [Signing.Table.outside, decide_eq_true_eq] at ht ⊢
    exact fun hm => ht (sub hm)

/-- Common finite presampling lifts a fixed-function identity to the public
lazy-table law, while preserving all previously filled entries. -/
theorem rawRun_eq_of_fixed {A : Type} (P Q : OracleComp Raw A) (initial : Cache)
    (same : ∀ sha : ByteArray → BindingDigest,
      simulateQ (Signing.Table.fixed sha) P = simulateQ (Signing.Table.fixed sha) Q) :
    Signing.Table.run (fun _ => $ᵗ BindingDigest) P initial =ᵈ
      Signing.Table.run (fun _ => $ᵗ BindingDigest) Q initial := by
  obtain ⟨pk, hp⟩ := Signing.Table.finiteKeys (K := ByteArray) (V := BindingDigest) P
  obtain ⟨qk, hq⟩ := Signing.Table.finiteKeys (K := ByteArray) (V := BindingDigest) Q
  let keys := pk ++ qk
  have hp' := extendKeyCover P pk keys hp (fun _ hx => List.mem_append_left qk hx)
  have hq' := extendKeyCover Q qk keys hq (fun _ hx => List.mem_append_right pk hx)
  have left := Signing.Table.fixedTableFrom (fun _ => $ᵗ BindingDigest) P keys 0 initial hp'
  have right := Signing.Table.fixedTableFrom (fun _ => $ᵗ BindingDigest) Q keys 0 initial hq'
  simp_rw [same] at left
  exact left.symm.trans right

/-- Equality in distribution of the complete public output for arbitrary
adaptive raw SHA clients, including any public prefix and replay observations
that the client returns. Private table contents remain internal. -/
theorem eagerClientWith_fromCache {A : Type} (classify : ByteArray → Option (ByteArray × ByteArray))
    (P : OracleComp Raw A) (initial : Cache) :
    Signing.Table.run (fun _ => $ᵗ BindingDigest) (simulateQ (eagerImplWith classify) P) initial =ᵈ
      Signing.Table.run (fun _ => $ᵗ BindingDigest) P initial :=
  rawRun_eq_of_fixed _ _ initial (fun sha => eagerClientWith_fixed classify sha P)

theorem eagerClient_fromCache {A : Type} (P : OracleComp Raw A) (initial : Cache) :
    Signing.Table.run (fun _ => $ᵗ BindingDigest) (simulateQ eagerImpl P) initial =ᵈ
      Signing.Table.run (fun _ => $ᵗ BindingDigest) P initial :=
  eagerClientWith_fromCache scalarB0Fields P initial

end DeviceBinding.SharedShaXmd
