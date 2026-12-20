-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaDirectRoles
import VCVio.OracleComp.QueryTracking.RandomOracle.Encoded

/-! # Exact public routing for the direct SHA-256 device roles

A caller can request a role through its typed entry point or query the raw
primitive at the corresponding bytes first. The routing experiment preserves
the joint law of the client's output and the completed physical digest cache.
-/
namespace DeviceBinding.SharedShaReplay
open OracleComp OracleSpec SharedShaXmd

abbrev DirectOracle (limbs reps : Nat) := DirectRole limbs reps →ₒ BindingDigest
abbrev DirectWorld (limbs reps : Nat) := unifSpec + (DirectOracle limbs reps + (ByteArray →ₒ BindingDigest))

noncomputable def directEncoding {limbs reps : Nat} (fits : limbs * reps ≤ 65536) :
    RandomOracleEncoding (DirectOracle limbs reps) ByteArray BindingDigest :=
  RandomOracleEncoding.ofSplit (Tail := fun _ => Unit) directAddress (readDirect limbs reps)
    (fun {_ _} h => (readDirect_sound fits _ _ h).symm)
    (fun s => by rw [readDirect_address fits s]; rfl)
    (fun _ => { toFun := fun d => (d, ()), invFun := Prod.fst, left_inv := fun _ => rfl,
                right_inv := fun ⟨_, ()⟩ => rfl })

/-- Direct binding and transfer are faithfully represented by typed ideal
cells with a public raw port. The same canonical bytes always route to the
same cell, even for an adaptive client that asks the raw port first. -/
theorem directRoles_sharedSHA {A : Type} {limbs reps : Nat} (fits : limbs * reps ≤ 65536)
    (P : OracleComp (DirectWorld limbs reps) A) :
    let E := directEncoding fits
    (simulateQ E.singleImpl P).run ∅ =ᵈ (do
      let z ← (simulateQ E.typedImpl P).run (∅,∅)
      let full ← E.fill z.2
      pure (z.1,full)) :=
  (directEncoding fits).singleImpl_run_evalDistEq_typedImpl_fill_of_injective (directAddress_injective fits) P


abbrev PublicDigestSpec := ByteArray →ₒ BindingDigest

private def packedResult {A : Type} (z : A × Cache) : A × PublicDigestSpec.QueryCache :=
  (z.1, ⟨z.2⟩)

private theorem publicDigest_step (t : Raw.Domain) (c : Cache) :
    packedResult <$> (Signing.Table.impl (fun _ => $ᵗ BindingDigest) t).run c =
      (PublicDigestSpec.romImpl t).run ⟨c⟩ := by
  cases t with
  | inl n =>
    change packedResult <$> ((fun a => (a,c)) <$> (liftM (unifSpec.query n) : ProbComp _)) = _
    rw [Functor.map_map]
    rfl
  | inr key =>
    change packedResult <$> (Signing.Table.impl (fun _ => $ᵗ BindingDigest) (.inr key)).run c =
      (PublicDigestSpec.randomOracle key).run ⟨c⟩
    rw [randomOracle.run_eq]
    cases hit : c key with
    | some answer =>
      simp [Signing.Table.impl, StateT.run, hit, packedResult]
    | none =>
      simp [Signing.Table.impl, StateT.run, hit, packedResult, map_eq_bind_pure_comp]
      rfl

/-- The project’s function-valued cache and the pinned VCVio cache implement
the same physical raw SHA execution, including the final table. -/
theorem publicDigest_cache {A : Type} (P : OracleComp Raw A) (c : Cache) :
    packedResult <$> runPublic P c = (simulateQ PublicDigestSpec.romImpl P).run ⟨c⟩ := by
  induction P using OracleComp.inductionOn generalizing c with
  | pure o => simp [runPublic, packedResult]
  | query_bind t next ih =>
    simp only [runPublic, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind] at *
    rw [← publicDigest_step, bind_map_left]
    exact bind_congr fun z => ih z.1 z.2

private def rawPort (limbs reps : Nat) : QueryImpl Raw (OracleComp (DirectWorld limbs reps))
  | .inl n => (DirectWorld limbs reps).query (.inl n)
  | .inr key => (DirectWorld limbs reps).query (.inr (.inr key))

private theorem encode_raw {limbs reps : Nat} (fits : limbs * reps ≤ 65536) {A : Type}
    (P : OracleComp Raw A) :
    simulateQ (directEncoding fits).encodeImpl (simulateQ (rawPort limbs reps) P) = P := by
  induction P using OracleComp.inductionOn with
  | pure o => simp
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, ih]
    cases t <;> rfl

/-- The actual public raw SHA client can be simulated by typed direct root
and transfer oracles plus the public remainder, with no change in its output
or reconstructed cache distribution. Every caller, including physical signing
and the three reads of a registered XMD expansion, may access the raw port. -/
theorem publicRaw_directRoles {limbs reps : Nat} (fits : limbs * reps ≤ 65536)
    {A : Type} (P : OracleComp Raw A) :
    let E := directEncoding fits
    packedResult <$> runPublic P (fun _ => none) =ᵈ (do
      let z ← (simulateQ E.typedImpl (simulateQ (rawPort limbs reps) P)).run (∅,∅)
      let full ← E.fill z.2
      pure (z.1,full)) := by
  dsimp only
  rw [publicDigest_cache, ← encode_raw fits P,
    (directEncoding fits).simulateQ_romImpl_simulateQ_encodeImpl, encode_raw fits P]
  exact directRoles_sharedSHA fits _

end DeviceBinding.SharedShaReplay
