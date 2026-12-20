-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayBounded

/-! Conservative logical query allowances. Each complete positional run
gets the raw prover budget and three reads each for decoration and
verification. The actual counter is for complete runs. These allowances
count repeated requests too, and do not estimate runtime. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (σ : Table) (P : Prover) (q : ℕ)
local notation "V" => setting p d n hash
local notation "A" => augmented p d n hash P
local notation "B" => simulateQ (cacheFirst σ) A

theorem cached_calls (bound : IsQueryBoundP P (fun t => t.isRight = true) q) :
    IsQueryBoundP B (fun t => t.isRight = true) (q+3) :=
  (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp
    (isQueryBoundP_cacheFirst σ A (q+3)
      ((isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (calls p d n hash P q bound)))

variable [DecidableEq Address]

theorem per_run (bound : IsQueryBoundP P (fun t => t.isRight = true) q) :
    IsQueryBoundP (proveVerify V A) (fun t => t.isRight = true) (q+6) ∧
    IsQueryBoundP (proveVerify V B) (fun t => t.isRight = true) (q+6) ∧
    IsQueryBoundP (liveRun V B) (fun t => t.isRight = true) (q+6) := by
  have hc := cached_calls p d n hash σ P q bound
  exact ⟨proveVerify_isQueryBoundP (V) A (q := q+3)
    ((isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (calls p d n hash P q bound)),
    proveVerify_isQueryBoundP (V) B hc,liveRun_isQueryBoundP (V) B hc⟩

/-- On each positional input the returned output and indices have an
actual fused log of at most this many fresh input positions. -/
theorem run_log (bound : IsQueryBoundP P (fun t => t.isRight = true) q)
    (c : Fin (q+6) → FieldWord) {u} (hu : u ∈ support (posRun V B (q+3) c)) :
    ∃ z ∈ support ((simulateQ (fusedImpl c) (proveVerify V B)).run ((∅, []), 0)),
      runOut V (q+3) (z.1,z.2.1) = u ∧ z.2.1.2.length ≤ q+6 := by
  rw [posRun_eq,support_map] at hu
  obtain ⟨z,hz,rfl⟩ := hu
  exact ⟨z,hz,rfl,fused_log_length_le c (V) B (cached_calls p d n hash σ P q bound) hz⟩

def allowance (q₁ q₂ runs : ℕ) := q₁ + (q₂+6)*runs

omit [DecidableEq Address] in
theorem allowance_sum (q₁ q₂ r : ℕ) (prefixCalls : ℕ) (each : Fin r → ℕ)
    (before : prefixCalls ≤ q₁) (per : ∀ i, each i ≤ q₂+6) :
    prefixCalls + ∑ i, each i ≤ allowance q₁ q₂ r := by
  refine Nat.add_le_add before ((Finset.sum_le_sum (fun i _ => per i)).trans ?_)
  simp [mul_comm]

noncomputable def expAllowance {X : Type} (q₁ q₂ : ℕ) (z : ProbComp (X × ℕ)) : ℝ≥0∞ :=
  ∑' r : ℕ, (allowance q₁ q₂ r : ℝ≥0∞) * Pr{let j ← Prod.snd <$> z}[j = r]

omit [DecidableEq Address] in
theorem exp_allowance {X : Type} (q₁ q₂ : ℕ) (z : ProbComp (X × ℕ)) :
    expAllowance q₁ q₂ z = q₁ + ((q₂ : ℝ≥0∞)+6) * expRuns z := by
  simp only [expAllowance,expRuns,allowance,Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul,
    add_mul,mul_assoc,tsum_add,ENNReal.tsum_mul_left,tsum_prEvent_eq_one,mul_one]

end DeviceBinding.SharpDate.Replay
