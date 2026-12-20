-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayAlias

/-! Exact laws for successive first-accepting rounds at a fixed centre.
Compatibility is tested after the rounds. A scalar alias is therefore
paid even though its raw alternative passed the local verifier. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential

namespace HonestRun
open Rewinding

variable {Q U Y : Type} (T : Q → U)
local notation "red" => coins (S := ℕ) + counted T

theorem single_sequence : ∀ {m : ℕ}
    (rounds : Fin m → OracleComp (unifSpec + rerunSpec Q U) (Option Y)),
    (∀ i s z, z ∈ support ((simulateQ (red) (rounds i)).run s) →
      z.2 = s+1 ∧ z.1.isSome = true) →
    ∀ s z, z ∈ support ((simulateQ (red) (untilFail rounds)).run s) →
      z.2 = s+m ∧ z.1.isSome = true
  | 0, _, _, s, z, hz => by
    simp [untilFail] at hz
    subst z
    exact ⟨rfl,rfl⟩
  | m+1, rounds, one, s, z, hz => by
    rw [run_untilFail_succ,mem_support_bind_iff] at hz
    obtain ⟨⟨a,k⟩,ha,hz⟩ := hz
    have H := one 0 s _ ha
    change k = s+1 ∧ a.isSome = true at H
    obtain ⟨rfl,h⟩ := H
    obtain ⟨a,rfl⟩ := Option.isSome_iff_exists.mp h
    rw [support_map] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    have tail := single_sequence (fun i => rounds i.succ)
      (fun i => one i.succ) _ y hy
    exact ⟨tail.1.trans (by omega),by simpa using tail.2⟩

theorem product : ∀ {m : ℕ}
    (rounds : Fin m → OracleComp (unifSpec + rerunSpec Q U) (Option Y))
    (ok : Fin m → Y → Prop) (pass : Fin m → ℝ≥0∞),
    (∀ i s, Pr{let z ← (simulateQ (red) (rounds i)).run s}[
      ∃ y, z.1 = some y ∧ ok i y] = pass i) →
    ∀ s, Pr{let z ← (simulateQ (red) (untilFail rounds)).run s}[
      ∃ rs, z.1 = some rs ∧ ∀ i, ok i (rs i)] = ∏ i, pass i
  | 0, _, ok, _, _, s => by
    simp [untilFail,prEvent_pure_prop]
    exact funext (fun i => i.elim0)
  | m+1, rounds, ok, pass, hr, s => by
    classical
    rw [run_untilFail_succ,Fin.prod_univ_succ,← hr 0 s,prEvent_bind_eq_tsum,
      prEvent_eq_tsum_ite ((simulateQ (red) (rounds 0)).run s)
        (fun z => ∃ a, z.1 = some a ∧ ok 0 a),← ENNReal.tsum_mul_right]
    refine tsum_congr ?_
    rintro ⟨_ | a,k⟩
    · simp [prEvent_pure_prop]
    · have h := product (fun i => rounds i.succ)
        (fun i => ok i.succ) (fun i => pass i.succ) (fun i => hr i.succ) k
      have ex : (∃ x, a = x ∧ ok 0 x) ↔ ok 0 a := by simp
      simp only [prEvent_map,Option.some.injEq,ex]
      by_cases good : ok 0 a
      · rw [ite_eq_left good,← h]
        apply congrArg (_ * ·)
        refine prEvent_congr_of_support _ _ _ fun z _ => ?_
        rcases z with ⟨_ | rest,t⟩
        · simp
        · simp [Fin.forall_fin_succ,good]
      · rw [ite_eq_right good,zero_mul]
        apply mul_eq_zero_of_right
        rw [prEvent_eq_zero_iff]
        rintro ⟨_ | rest,t⟩ _
        · simp
        · simp [Fin.forall_fin_succ,good]

end HonestRun
end DeviceBinding.SharpDate.Replay
