-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayTrial
import Socket.Credential.TraceLimit

/-! Operational cutoff. The one initial run always occurs. A single
budget of t additional full executions covers the three sibling searches.
The projector erases all siblings on exhaustion, preserving the original
packet and the three verifier replies even when the keyed test fails. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
variable [DecidableEq Address] (σ : Table) (P : Prover) (q : ℕ)
local notation "V" => setting p d n hash
local notation "A" => augmented p d n hash P
local notation "R" => full p d n hash σ P q
local notation "T" => trial p d n hash σ P q
open Socket.FirstAccepting.RunLimit

variable (t : ℕ)

noncomputable def cappedTrial : ProbComp (Saved × ℕ) :=
  (fun r : Raw × ℕ => (keep r.1,r.2)) <$>
    Trace.cappedReplay (V) slots (q+3) t (simulateQ (cacheFirst σ) A)

omit [DecidableEq Address] in
theorem capped_budget :
    IsQueryBoundP (Trace.capped (V) slots (q+3) t)
      (fun a => a.isRight = true) (t+1) :=
  Trace.capped_budget (V) slots (q+3) t

theorem capped_law :
    cappedTrial p d n hash σ P q t =ᵈ keepOriginal (t+1) <$> T := by
  let f : Raw × ℕ → Saved × ℕ := fun r => (keep r.1,r.2)
  have eq : (fun r : Raw × ℕ => f (keepOriginal (t+1) r)) =
      (fun r : Raw × ℕ => keepOriginal (t+1) (f r)) := by
    funext z
    by_cases h : t+1 < z.2
    · simp [f,keep,keepOriginal,h]
    · simp [f,keep,keepOriginal,h]
  have law := (Trace.capped_law (V) slots (q+3) t (simulateQ (cacheFirst σ) A)).map f
  rw [Functor.map_map, eq] at law
  rw [trial,Functor.map_map]
  exact law

theorem capped_original (bound : IsQueryBoundP P (fun a => a.isRight = true) q) :
    (fun r => r.1.1) <$> cappedTrial p d n hash σ P q t =ᵈ original p d n hash σ P := by
  have law := (capped_law p d n hash σ P q t).map (fun r => r.1.1)
  have eq : (fun r : Saved × ℕ => (keepOriginal (t+1) r).1.1) =
      fun r : Saved × ℕ => r.1.1 := by
    funext z
    unfold keepOriginal
    split <;> rfl
  rw [Functor.map_map,eq] at law
  exact law.trans (original_law p d n hash σ P q bound)

theorem capped_support {r} (mem : r ∈ support (cappedTrial p d n hash σ P q t)) :
    r.2 ≤ t+1 := by
  rw [support_eq_of_evalDistEq (capped_law p d n hash σ P q t),support_map] at mem
  obtain ⟨z,_,rfl⟩ := mem
  unfold keepOriginal
  split
  · exact le_rfl
  · exact Nat.le_of_not_gt (by assumption)

end DeviceBinding.SharpDate.Replay
