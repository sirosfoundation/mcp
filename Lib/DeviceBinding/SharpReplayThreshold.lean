-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayPriorCap
import DeviceBinding.SharpReplayRational

/-! The cutoff threshold for this first-accepting program only.
A full return must have used four runs. Any genuine prior hit makes
the complete sibling set impossible at every cap. -/

namespace DeviceBinding.SharpDate.Replay.HonestRun
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec ENNReal
open Socket.FirstAccepting.RunLimit
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (w : Credential) (r : Honest.Draw d) [DecidableEq Address] (start : Table)
    (x : BLSScalar) (ready : Eligible p d w r.t r.rho x)

local notation "P" => threeCalls p d n hash cyclic w r
local notation "Q" => Honest.queries p d n hash cyclic w r
local notation "T" => trial p d n hash start P 3
local notation "C" => cappedTrial p d n hash start P 3

include ready

theorem sibling_cost {z} (hz : z ∈ support T) (got : z.1.2 ≠ none) :
    (∀ i, start (Q i) = none) ∧ z.2 = 4 := by
  have clear : ∀ i, start (Q i) = none := by
    intro i
    by_contra hit
    exact got (Honest.occupied_none p d n hash cyclic w r start i hit hz)
  rw [Honest.trial_fresh p d n hash cyclic w r start clear] at hz
  exact ⟨clear,four p d n hash cyclic w r x ready hz⟩

theorem threshold (limit : ℕ) {z} (hz : z ∈ support T) :
    Found p d n hash (keepOriginal (limit+1) z).1.1 (keepOriginal (limit+1) z).1.2 ↔
      3 ≤ limit ∧ Found p d n hash z.1.1 z.1.2 := by
  cases hs : z.1.2 with
  | none =>
    unfold keepOriginal
    split <;> simp [Found,hs]
  | some s =>
    have cost := (sibling_cost p d n hash cyclic w r start x ready hz
      (Option.isSome_iff_ne_none.mp (by rw [hs]; rfl))).2
    unfold keepOriginal
    by_cases large : 3 ≤ limit
    · rw [ite_eq_right (by omega),and_iff_right large,hs]
    · rw [ite_eq_left (by omega)]
      simp [Found,large]

theorem capped_success (limit : ℕ) :
    Pr{let z ← C limit}[Found p d n hash z.1.1 z.1.2] =
      if 3 ≤ limit then Pr{let z ← T}[Found p d n hash z.1.1 z.1.2] else 0 := by
  rw [(capped_law p d n hash start P 3 limit).prEvent_eq,prEvent_map]
  split
  · rename_i h
    exact prEvent_congr_of_support _ _ _ (fun z hz =>
      (threshold p d n hash cyclic w r start x ready limit hz).trans (and_iff_right h))
  · rename_i h
    exact (prEvent_eq_zero_iff _ _).mpr fun z hz yes =>
      h ((threshold p d n hash cyclic w r start x ready limit hz).mp yes).1

theorem four_required (fresh : ∀ i, start (Q i) = none) (limit : ℕ) :
    0 < Pr{let z ← C limit}[Found p d n hash z.1.1 z.1.2] ↔ 3 ≤ limit := by
  rw [capped_success p d n hash cyclic w r start x ready limit,
    Honest.trial_fresh p d n hash cyclic w r start fresh]
  split
  · rename_i yes
    rw [hits p d n hash cyclic w r x ready]
    exact iff_of_true hitRate_pos yes
  · simp [*]

end DeviceBinding.SharpDate.Replay.HonestRun
