-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaReplayFixed
import DeviceBinding.SigningLateReplay
import DeviceBinding.P256Usable

namespace DeviceBinding.SharedShaReplay

open OracleComp OracleSpec SharedShaXmd ENNReal

set_option exponentiation.threshold 1024
set_option maxRecDepth 3500

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

abbrev LateObservation := Signing.LateOutcome P256Scalar P256Point ByteArray × BindingDigest

def observedOriginalWin (secret : P256Scalar) (z : LateObservation) : Prop :=
  Signing.LateOriginalWin p256XModOrder p256Generator (secret • p256Generator)
    (fun _ => InnerDigestSigning.p256Representative z.2) z.1

def observedFullWin (secret : P256Scalar) (z : LateObservation) : Prop :=
  Signing.LateFullWin p256XModOrder p256Generator (secret • p256Generator)
    (fun _ => InnerDigestSigning.p256Representative z.2) z.1

private theorem original_fixed (secret : P256Scalar) (shaFn : ByteArray → BindingDigest)
    (fallback : ByteArray) (out : Signing.LateOutcome P256Scalar P256Point ByteArray) :
    observedOriginalWin secret (out, shaFn (Signing.lateSignatureOutput fallback out.target out.signature).1) ↔
      Signing.LateOriginalWin p256XModOrder p256Generator (secret • p256Generator)
        (InnerDigestSigning.p256Representative ∘ shaFn) out := by
  obtain ⟨target, signature, originalLog, allLog⟩ := out
  cases target <;> cases signature <;>
    simp [observedOriginalWin, Signing.LateOriginalWin, Signing.lateSignatureOutput]

private theorem full_fixed (secret : P256Scalar) (shaFn : ByteArray → BindingDigest)
    (fallback : ByteArray) (out : Signing.LateOutcome P256Scalar P256Point ByteArray) :
    observedFullWin secret (out, shaFn (Signing.lateSignatureOutput fallback out.target out.signature).1) ↔
      Signing.LateFullWin p256XModOrder p256Generator (secret • p256Generator)
        (InnerDigestSigning.p256Representative ∘ shaFn) out := by
  obtain ⟨target, signature, originalLog, allLog⟩ := out
  cases target <;> cases signature <;>
    simp [observedFullWin, Signing.LateFullWin, Signing.ClaimWin, Signing.StrongWin, Signing.lateSignatureOutput]

/-- Freeze the coherent SHA table. The usual randomized-ECDSA late-point
loss applies to the actual physical replay signing calls, with the original
and full chronological logs and the digest from the same raw function. -/
theorem lateProgram_fixed_original_le_full (secret : P256Scalar) (hSecret : secret ≠ 0)
    (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (client : ReplayClient)
    (fallback : ByteArray) (q : Nat)
    (hBudget : ∀ st, IsQueryBoundP (client.replays (secret • p256Generator) st)
      (fun t => physicalSignCost t = true) q) :
    let trial := simulateQ (Signing.Table.fixed shaFn) (lateProgram secret shake client fallback)
    Pr{let z ← trial}[observedOriginalWin secret z] ≤
      Pr{let z ← trial}[observedFullWin secret z] + q * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) := by
  dsimp only
  rw [lateProgram_fixed]
  simp only [prEvent_map, original_fixed, full_fixed]
  exact Signing.lateOriginalWin_le_full p256XModOrder p256Generator
    (InnerDigestSigning.p256Representative ∘ shaFn) secret p256Generator_ne_zero (client.fixed shaFn shake)
    q (p256Order - 9) (fun st => fixedClient_signBudget shaFn shake _ q (hBudget st))
    (fun msg => p256_usableNonces_lower secret (InnerDigestSigning.p256Representative (shaFn msg)) hSecret)

private theorem average_bound {A B : Type} (draw : ProbComp A) (trial : A → ProbComp B)
    (first later : B → Prop) (loss : ℝ≥0∞)
    (h : ∀ a, Pr{let z ← trial a}[first z] ≤ Pr{let z ← trial a}[later z] + loss) :
    Pr{let z ← draw >>= trial}[first z] ≤ Pr{let z ← draw >>= trial}[later z] + loss := by
  let _ : MeasurableSpace A := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete draw trial first,
    prEvent_bind_eq_lintegral_of_discrete draw trial later]
  calc _ ≤ ∫⁻ a, (Pr{let z ← trial a}[later z] + loss) ∂evalDist draw := MeasureTheory.lintegral_mono h
    _ = (∫⁻ a, Pr{let z ← trial a}[later z] ∂evalDist draw) + loss * evalDist draw Set.univ := by
      rw [MeasureTheory.lintegral_add_right _ measurable_const, MeasureTheory.lintegral_const]
    _ ≤ _ := add_le_add_right (mul_le_of_le_one_right' (evalDist_apply_univ_le_one draw)) _

/-- Average the exact chronological signing bound over the one lazy raw SHA
table. The initial table can include earlier public queries and is retained
through the original pass, replays and final checking. -/
theorem lateProgram_original_le_full (secret : P256Scalar) (hSecret : secret ≠ 0)
    (shake : ByteArray → Prefix128) (client : ReplayClient) (fallback : ByteArray)
    (initial : Cache) (q : Nat)
    (hBudget : ∀ st, IsQueryBoundP (client.replays (secret • p256Generator) st)
      (fun t => physicalSignCost t = true) q) :
    let trial := Signing.Table.run (fun _ => $ᵗ BindingDigest) (lateProgram secret shake client fallback) initial
    Pr{let z ← trial}[observedOriginalWin secret z] ≤
      Pr{let z ← trial}[observedFullWin secret z] + q * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) := by
  obtain ⟨_, law⟩ := lateProgram_lazy_fixed secret shake client fallback initial
  dsimp only
  rw [law.prEvent_eq (observedOriginalWin secret), law.prEvent_eq (observedFullWin secret)]
  apply average_bound
  intro cache
  simpa only [lateProgram_fixed] using lateProgram_fixed_original_le_full secret hSecret
    (fun key => (cache key).getD 0) shake client fallback q hBudget

def observedStrongWin (secret : P256Scalar) (fallback : ByteArray) (z : LateObservation) : Prop :=
  let candidate := Signing.lateSignatureOutput fallback z.1.target z.1.signature
  Signing.StrongWin p256XModOrder p256Generator (secret • p256Generator)
    (fun _ => InnerDigestSigning.p256Representative z.2) z.1.allLog candidate.1 candidate.2

theorem observedStrongWin_ne_fallbackSignature (secret : P256Scalar) (fallback : ByteArray)
    (z : LateObservation) (hz : observedStrongWin secret fallback z) :
    (Signing.lateSignatureOutput fallback z.1.target z.1.signature).2 ≠ (0, 0) := by
  intro he
  have hr := hz.1.1
  exact hr (congrArg Prod.fst he)

private theorem originalFull_to_strong (secret : P256Scalar) (fallback : ByteArray) (z : LateObservation)
    (h : observedFullWin secret z) : observedStrongWin secret fallback z := by
  rcases h with ⟨target, signature, ht, hs, win⟩
  simpa only [observedStrongWin, ht, hs, Signing.lateSignatureOutput] using win.2

private theorem strongProgram_win (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (client : ReplayClient) (fallback : ByteArray) (initial : Cache) :
    Pr{let z ← Signing.Table.run (fun _ => $ᵗ BindingDigest) (strongProgram secret shake client fallback) initial}[z = true] =
      Pr{let z ← Signing.Table.run (fun _ => $ᵗ BindingDigest) (lateProgram secret shake client fallback) initial}[observedStrongWin secret fallback z] := by
  classical
  have h : strongProgram secret shake client fallback =
      (fun z => decide (observedStrongWin secret fallback z)) <$> lateProgram secret shake client fallback := by
    rw [map_eq_bind_pure_comp]
    rfl
  rw [h]
  simp only [Signing.Table.run, simulateQ_map, StateT.run_map, Functor.map_map, decide_eq_true_eq]

/-- The late original win in the actual one-table execution is bounded by the
same experiment's capped strong trial and the physical replay nonce loss. -/
theorem lateProgram_original_le_strong (secret : P256Scalar) (hSecret : secret ≠ 0)
    (shake : ByteArray → Prefix128) (client : ReplayClient) (fallback : ByteArray)
    (initial : Cache) (q : Nat)
    (hBudget : ∀ st, IsQueryBoundP (client.replays (secret • p256Generator) st)
      (fun t => physicalSignCost t = true) q) :
    Pr{let z ← Signing.Table.run (fun _ => $ᵗ BindingDigest) (lateProgram secret shake client fallback) initial}[observedOriginalWin secret z] ≤
      Pr{let z ← Signing.Table.run (fun _ => $ᵗ BindingDigest) (strongProgram secret shake client fallback) initial}[z = true] +
        q * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) := by
  rw [strongProgram_win]
  apply (lateProgram_original_le_full secret hSecret shake client fallback initial q hBudget).trans
  exact add_le_add (prEvent_mono (Signing.Table.run (fun _ => $ᵗ BindingDigest)
    (lateProgram secret shake client fallback) initial) _ _ (originalFull_to_strong secret fallback)) le_rfl

end DeviceBinding.SharedShaReplay
