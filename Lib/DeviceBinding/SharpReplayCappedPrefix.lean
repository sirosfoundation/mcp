-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayCapped
import DeviceBinding.SharpReplayPrefix
import Socket.Credential.LimitedClients

/-! The exact stopped law with all original replies and the successful
pre-nonce log, followed by a single count tail before any case split. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential
open Socket.FirstAccepting.RunLimit

variable (p : Parameters) (d : Request) (hash : Digest)
  {St Log N : Type} [DecidableEq Address] [SampleableType N]
  (start : ProbComp (St × Table × Log)) (encode : N → PluginNonce) (P : St → N → Prover)
  (q₂ : ℕ)

local notation "PT" => prefixTrial p d hash start encode P q₂
local notation "PO" => prefixOriginal p d hash start encode P

variable (t : ℕ)

noncomputable def cappedPrefix : ProbComp ((Log × N × Saved) × ℕ) := do
  let (st,σ,log) ← start
  let n ← $ᵗ N
  (fun r => ((log,n,r.1),r.2)) <$> cappedTrial p d (encode n) hash σ (P st n) q₂ t

def trim (t : ℕ) (r : (Log × N × Saved) × ℕ) : (Log × N × Saved) × ℕ :=
  if t+1 < r.2 then ((r.1.1,r.1.2.1,r.1.2.2.1,none),t+1) else r

local notation "PC" => cappedPrefix p d hash start encode P q₂ t

theorem clip_law : PC =ᵈ trim t <$> PT := by
  simp only [cappedPrefix,prefixTrial,map_bind]
  apply EvalDistEq.bind_right
  rintro ⟨st,σ,log⟩
  apply EvalDistEq.bind_right
  intro n
  let put (r : Saved × ℕ) := ((log,n,r.1),r.2)
  have eq : (fun r => put (keepOriginal (t+1) r)) = fun r => trim t (put r) := by
    funext z
    by_cases h : t+1 < z.2
    · simp [put,keepOriginal,trim,h]
    · simp [put,keepOriginal,trim,h]
  have law := (capped_law p d (encode n) hash σ (P st n) q₂ t).map put
  rw [Functor.map_map, eq] at law
  rw [Functor.map_map]
  exact law

theorem capped_prefix_law
    (bound : ∀ st n, IsQueryBoundP (P st n) (fun t => t.isRight = true) q₂) :
    project <$> PC =ᵈ PO := by
  have law := (clip_law p d hash start encode P q₂ t).map project
  have eq : (fun r : (Log × N × Saved) × ℕ => project (trim t r)) = project := by
    funext z
    unfold trim
    split <;> rfl
  rw [Functor.map_map,eq] at law
  exact law.trans (prefix_law p d hash start encode P q₂ bound)

theorem capped_prefix_support {r} (mem : r ∈ support PC) :
    r.2 ≤ t+1 ∧ (∀ s, r.1.2.2.2 = some s → Native p d (encode r.1.2.1) hash r.1.2.2.1.1 s) := by
  rw [support_eq_of_evalDistEq (clip_law p d hash start encode P q₂ t),support_map] at mem
  obtain ⟨z,hz,rfl⟩ := mem
  unfold trim
  split
  · exact ⟨le_rfl,fun _ e => nomatch e⟩
  · exact ⟨Nat.le_of_not_gt (by assumption),fun _ h =>
      prefix_supported p d hash start encode P q₂ hz h⟩

noncomputable def tail (q₂ t : ℕ) : ℝ≥0∞ :=
  ((q₂ : ℝ≥0∞) + 7) / ((t+1 : ℕ) : ℝ≥0∞)

/-- One tail for an arbitrary event of the entire retained output. -/
theorem clipped_event (event : (Log × N × Saved) × ℕ → Prop) :
    Pr{let z ← PC}[event z] ≤ Pr{let z ← PT}[event z] + tail q₂ t := by
  have over := (Pair.count_tail PT (t+1) (Nat.succ_pos t)).trans
    (ENNReal.div_le_div_right (prefix_cost p d hash start encode P q₂) _)
  rw [(clip_law p d hash start encode P q₂ t).prEvent_eq,prEvent_map]
  refine le_trans ?_ ((prEvent_or_le _ _ _).trans (add_le_add le_rfl over))
  apply prEvent_mono
  intro r h
  by_cases off : t+1 < r.2
  · exact .inr off
  · exact .inl (by simpa only [trim,ite_eq_right off] using h)

end DeviceBinding.SharpDate.Replay
