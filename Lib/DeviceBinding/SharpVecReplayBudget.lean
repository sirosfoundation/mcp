-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecReplayPrefix
import DeviceBinding.SharpReplayAccounting

/-! Conservative logical query allowances. Each complete positional run
gets the raw prover budget and three reads each for decoration and
verification. The actual counter is for complete runs. These allowances
count repeated requests too, and do not estimate runtime. -/

namespace DeviceBinding.SharpVec.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
variable {L N D : ℕ}
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential

variable (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (σ : Table L N D) (P : Prover L N D) (q : ℕ)
local notation "V" => setting p n hash
local notation "A" => augmented p n hash P
local notation "B" => simulateQ (cacheFirst σ) A

theorem cached_calls (bound : IsQueryBoundP P (fun t => t.isRight = true) q) :
    IsQueryBoundP B (fun t => t.isRight = true) (q+3) :=
  (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp
    (isQueryBoundP_cacheFirst σ A (q+3)
      ((isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (calls p n hash P q bound)))

variable [DecidableEq (Address L N D)]

theorem per_run (bound : IsQueryBoundP P (fun t => t.isRight = true) q) :
    IsQueryBoundP (proveVerify V A) (fun t => t.isRight = true) (q+6) ∧
    IsQueryBoundP (proveVerify V B) (fun t => t.isRight = true) (q+6) ∧
    IsQueryBoundP (liveRun V B) (fun t => t.isRight = true) (q+6) := by
  have hc := cached_calls p n hash σ P q bound
  exact ⟨proveVerify_isQueryBoundP (V) A (q := q+3)
    ((isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (calls p n hash P q bound)),
    proveVerify_isQueryBoundP (V) B hc,liveRun_isQueryBoundP (V) B hc⟩

/-- On each positional input the returned output and indices have an
actual fused log of at most this many fresh input positions. -/
theorem run_log (bound : IsQueryBoundP P (fun t => t.isRight = true) q)
    (c : Fin (q+6) → FieldWord) {u} (hu : u ∈ support (posRun V B (q+3) c)) :
    ∃ z ∈ support ((simulateQ (fusedImpl c) (proveVerify V B)).run ((∅, []), 0)),
      runOut V (q+3) (z.1,z.2.1) = u ∧ z.2.1.2.length ≤ q+6 := by
  rw [posRun_eq,support_map] at hu
  obtain ⟨z,hz,rfl⟩ := hu
  exact ⟨z,hz,rfl,fused_log_length_le c (V) B (cached_calls p n hash σ P q bound) hz⟩

theorem incompatible (i : Fin 3) (a b : FieldWord) :
    (slots i).compat a b = false ↔ scalarAnswer b = scalarAnswer a :=
  SharpDate.Replay.incompatible i a b

theorem factor_loss (q : ℕ) :
    loss q = ((q : ℝ≥0∞) + 6) * SharpDate.Replay.scalarFee :=
  SharpDate.Replay.factor_loss q

end DeviceBinding.SharpVec.Replay

namespace DeviceBinding.SharpVec.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
open SharpDate.Replay (allowance expAllowance exp_allowance Nonce32 nonce32 nonce_inj scalarFee)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {L N D : ℕ} (p : Config L N D) (hash : Digest L N D)
  {St Log Nonce : Type} [DecidableEq (Address L N D)] [SampleableType Nonce]
  (start : ProbComp (St × Table L N D × Log)) (encode : Nonce → PluginNonce)
  (P : St → Nonce → Prover L N D) (q₂ : ℕ) (limit : Option ℕ)

/-- One real prefix and one fresh nonce in both variants. -/
noncomputable def play : ProbComp ((Log × Nonce × Saved L N D) × ℕ) :=
  match limit with
  | none => prefixTrial p hash start encode P q₂
  | some t => cappedPrefix p hash start encode P q₂ t

noncomputable def surcharge (q₂ : ℕ) (limit : Option ℕ) : ℝ≥0∞ :=
  match limit with
  | none => 0
  | some t => tail q₂ t

noncomputable def price (Nonce : Type) [Fintype Nonce]
    (q₁ q₂ : ℕ) (limit : Option ℕ) : ℝ≥0∞ :=
  (q₁ : ℝ≥0∞) / Fintype.card Nonce + loss q₂ + surcharge q₂ limit

def Costs {X : Type} (q₁ q₂ : ℕ) (limit : Option ℕ)
    (game : ProbComp (X × ℕ)) : Prop :=
  match limit with
  | none => expRuns game ≤ (q₂ : ℝ≥0∞)+7 ∧
      expAllowance q₁ q₂ game ≤ q₁ + ((q₂ : ℝ≥0∞)+6)*(q₂+7)
  | some t => ∀ r ∈ support game, r.2 ≤ t+1 ∧
      allowance q₁ q₂ r.2 ≤ q₁ + (q₂+6)*(t+1)

theorem price32 (q₁ q₂ : ℕ) (limit : Option ℕ) :
    price Nonce32 q₁ q₂ limit =
      (q₁ : ℝ≥0∞) / 2^256 + ((q₂ : ℝ≥0∞)+6)*scalarFee + surcharge q₂ limit := by
  simp only [price,Nonce32,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,factor_loss]

local notation "R" => play p hash start encode P q₂ limit
local notation "O" => prefixOriginal p hash start encode P

theorem play_law (bound : ∀ st n, IsQueryBoundP (P st n) (fun u => u.isRight = true) q₂) :
    project <$> R =ᵈ O := by
  cases limit with
  | none => exact prefix_law p hash start encode P q₂ bound
  | some t => exact capped_prefix_law p hash start encode P q₂ t bound

theorem play_saved {z} (hz : z ∈ support R) :
    (∃ st σ, (st,σ,z.1.1) ∈ support start) ∧
    ∀ s, z.1.2.2.2 = some s → Native p (encode z.1.2.1) hash z.1.2.2.1.1 s := by
  constructor
  · cases limit <;> simp only [play,prefixTrial,cappedPrefix,mem_support_bind_iff,support_map] at hz
    all_goals
      obtain ⟨⟨st,σ,log⟩,hs,_,_,_,_,rfl⟩ := hz
      exact ⟨st,σ,hs⟩
  · cases limit with
    | none => exact fun _ h => prefix_supported p hash start encode P q₂ hz h
    | some t => exact (capped_prefix_support p hash start encode P q₂ t hz).2

theorem play_cost (q₁ : ℕ) : Costs q₁ q₂ limit R := by
  cases limit with
  | none =>
    have cost := prefix_cost p hash start encode P q₂
    refine ⟨cost,?_⟩
    rw [exp_allowance]
    exact add_le_add le_rfl (mul_le_mul' le_rfl cost)
  | some t =>
    intro r hr
    have budget := (capped_prefix_support p hash start encode P q₂ t hr).1
    exact ⟨budget,Nat.add_le_add_left (Nat.mul_le_mul_left _ budget) _⟩

theorem play_missing [Fintype Nonce] (x : BLSScalar)
    (inj : Function.Injective encode) (q₁ : ℕ)
    (size : ∀ z ∈ support start, CacheSize z.2.1 q₁)
    (bound : ∀ st n, IsQueryBoundP (P st n) (fun u => u.isRight = true) q₂) :
    Pr{let z ← R}[
      Accepted p (encode z.1.2.1) hash x z.1.2.2.1 ∧
        ¬ Found p (encode z.1.2.1) hash z.1.2.2.1 z.1.2.2.2] ≤
      price Nonce q₁ q₂ limit := by
  cases limit with
  | none =>
    rw [price,surcharge,add_zero]
    exact prefix_missing p hash start encode P q₂ x inj q₁ size bound
  | some t => exact (prefix_capped p hash start encode P q₂ t x inj q₁ size bound).2.2

end DeviceBinding.SharpVec.Replay
