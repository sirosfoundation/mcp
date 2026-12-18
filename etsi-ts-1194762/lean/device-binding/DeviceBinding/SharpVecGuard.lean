-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpCommonGatedRate
import DeviceBinding.SharpHonestLoss

/-! Exact probabilities for independent commitment blinders and holder
shift. Signing draws are accounted for separately. All tests are on the
original draws, including the values causing early termination. -/

namespace DeviceBinding.SharpVec.Honest.Guard
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
open SharpDate.Honest (fee cancellation)
open SharpDate.Honest.Online.Common (gated_rate)

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

variable {N : ℕ}

theorem all_coordinates (P : Fin N → BLSScalar → Prop)
    (rate : ∀ i, Pr{let b ← $ᵗ BLSScalar}[P i b] = 1 - fee) :
    Pr{let r ← $ᵗ (Fin N → BLSScalar)}[∀ i, P i (r i)] = (1 - fee) ^ N := by
  induction N with
  | zero =>
    rw [pow_zero]
    exact prEvent_eq_one_of_forall_mem_support _ _ (fun _ _ i => i.elim0)
  | succ n ih =>
    let tail := fun i : Fin n => P i.succ
    have law := SampleableType.prEvent_uniformSample_pair_of_bijective
      (α := BLSScalar) (β := Fin n → BLSScalar) (γ := Fin (n + 1) → BLSScalar)
      (g := fun h t => (Fin.cons h t : Fin (n + 1) → BLSScalar))
      (Fin.consEquiv (fun _ : Fin (n + 1) => BLSScalar)).bijective
      (fun r => ∀ i, P i (r i))
    have step := prEvent_bind_bind_and ($ᵗ BLSScalar) ($ᵗ (Fin n → BLSScalar))
      (P 0) (fun r => ∀ i, tail i (r i))
    rw [rate 0,ih tail (fun i => rate i.succ),← pow_succ'] at step
    rw [← law]
    simpa only [prEvent_norm,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,tail] using step

theorem commitments (fixed : Fin N → BlsG1) (g : BlsG1)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • g)) :
    Pr{let r ← $ᵗ (Fin N → BLSScalar)}[∀ i, fixed i + r i • g ≠ 0] = (1 - fee) ^ N := by
  refine all_coordinates (fun i b => fixed i + b • g ≠ 0) fun i => ?_
  obtain ⟨a,ha⟩ := cyclic.surjective (fixed i)
  change a • g = fixed i at ha
  rw [← ha,← cancellation a,← prEvent_not_eq_one_sub]
  refine prEvent_congr _ _ _ (fun b => ?_)
  rw [← add_smul]
  exact not_congr ⟨fun h => cyclic.injective (h.trans (zero_smul _ _).symm),
    fun h => by rw [h,zero_smul]⟩

theorem holder (h : BLSScalar) (base : BlsG1) (nz : base ≠ 0) :
    Pr{let b ← $ᵗ BLSScalar}[(h + b) • base ≠ 0] = 1 - fee := by
  rw [← cancellation h,← prEvent_not_eq_one_sub]
  refine prEvent_congr _ _ _ (fun b => ?_)
  exact not_congr ⟨fun e => by_contra (fun he => smul_ne_zero he nz e),
    fun e => by rw [e,zero_smul]⟩

theorem preparation {A : Type} (fixed : Fin N → BlsG1) (g : BlsG1)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • g))
    (h : BLSScalar) (base : BlsG1) (nz : base ≠ 0)
    (next : (Fin N → BLSScalar) → BLSScalar → ProbComp A) (pass : A → Prop)
    (gate : ∀ r b a, a ∈ support (next r b) →
      (pass a ↔ (h + b) • base ≠ 0 ∧ ∀ i, fixed i + r i • g ≠ 0)) :
    Pr{let a ← (do let r ← $ᵗ (Fin N → BLSScalar); let b ← $ᵗ BLSScalar; next r b)}[pass a] =
      (1 - fee) ^ (N + 1) := by
  rw [pow_succ,← commitments fixed g cyclic,← holder h base nz]
  refine gated_rate _ _ _ _ _ (fun r good => ?_) (fun r bad => ?_)
  · refine (gated_rate _ _ (fun b => (h + b) • base ≠ 0) _ 1 ?_ ?_).trans (mul_one _)
    · intro b ok
      exact prEvent_eq_one_of_forall_mem_support _ _ (fun a ha => (gate r b a ha).mpr ⟨ok,good⟩)
    · intro b failed
      exact prEvent_eq_zero_of_forall_mem_support _ _
        (fun a ha win => failed ((gate r b a ha).mp win).1)
  · apply prEvent_eq_zero_of_forall_mem_support
    intro a ha win
    rw [mem_support_bind_iff] at ha
    obtain ⟨b,_,hb⟩ := ha
    exact bad ((gate r b a hb).mp win).2

theorem signed {A : Type} (x : BLSScalar) (k : ℕ) (next : BLSScalar → ProbComp A)
    (pass : A → Prop)
    (hit : ∀ e, x + e ≠ 0 → Pr{let a ← next e}[pass a] = (1 - fee) ^ k)
    (miss : ∀ e, x + e = 0 → Pr{let a ← next e}[pass a] = 0) :
    Pr{let a ← ($ᵗ BLSScalar) >>= next}[pass a] = (1 - fee) ^ (k + 1) := by
  rw [gated_rate _ _ (fun e => ¬ x + e = 0) _ _ hit (fun e h => miss e (not_not.mp h)),
    prEvent_not_eq_one_sub,cancellation,pow_succ']

end DeviceBinding.SharpVec.Honest.Guard
