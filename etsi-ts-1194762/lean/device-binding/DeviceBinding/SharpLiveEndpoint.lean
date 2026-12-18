-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpLiveDistance
import DeviceBinding.SharpPrivacyExactCoin

/-! The verifier sees the issuer key scalar, the actual signing coin
and the presentation, including its decision, aborts, digest and cache.
The requester, signing input and unblinded response are not included.
Replay and extraction are scored separately on the same live experiment.
These equalities apply to the stated one-call experiment and simulator. -/

namespace DeviceBinding.SharpDate.Keyed.Live
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Honest OracleComp OracleSpec ENNReal
open Honest.Online Privacy Privacy.Sampled
variable {Raw : Type} (s : Scope) (R : Registration Raw) (i j : Inputs Raw)

open Session
def verifier (z : Run Raw) : BLSScalarˣ × BLSScalar × Published :=
  let t := (attachReplay z.2).1
  (z.1,Coin.read z.1 t,fromTrial s R z.1 t)

variable [DecidableEq Address]
local notation "I" => plan s i
local notation "T" => R.sampled (R.replayHolder I)
local notation "Y" => AcceptedRun R I
local notation "G" => ReturnedRun R I
local notation "H" => Touched R I
local notation "D" => tv (verifier s R <$> T) (coinSimulated s R)
local notation "a" => (1 - Honest.fee)^3
local notation "π" => Replay.HonestRun.hitRate

theorem projected : verifier s R <$> T =ᵈ coinReal s R i := by
  have eq := (R.sampled_replay_original I).map
    (fun z => (z.1,Coin.read z.1 z.2,fromTrial s R z.1 z.2))
  rw [Functor.map_map,Functor.map_map] at eq
  exact eq

variable (cov : ∀ p, R.Installed p → good s R i p)
include cov

theorem price_eq : D = tv (real s R i) (simulated s R) := by
  let : MeasurableSpace (BLSScalarˣ × BLSScalar × Published) := ⊤
  exact (measureETVDist_congr (projected s R i) EvalDistEq.rfl).trans
    (Privacy.Exact.same_distance s R i cov)

/-- The upper execution allowance here also covers arbitrary priors.
The finite prior cover is needed only for a numerical estimate of TV. -/
theorem one_show :
    ((fun z => (z.1,(attachReplay z.2).1)) <$> T =ᵈ
      (fun z => (z.1,attach z.2)) <$> R.sampled (R.holderClient I)) ∧
    (∀ p, IsQueryBoundP (R.replayHolder I p) (fun u => u.isRight = true) 1) ∧
    Pr{let z ← T}[Y z] = a ∧
    D = Pr{let z ← T}[H z] ∧
    Pr{let z ← T}[Y z ∧ G z] = (a - D) * π ∧
    completeRuns T (fun z => counter z.2) ≤ 10 * a ∧
    (∀ m, (∀ p, R.Installed p → limited s m p) → D ≤ rate m) := by
  rw [price_eq s R i cov]
  exact ⟨R.sampled_replay_original I,R.replay_calls I,R.sampled_replay_exact I cov,
    contact_tv s R i cov,recovered_mass s R i cov,R.sampled_honest_cost I cov,
    fun m cap => (covered_prior s R i cov m cap).1⟩

theorem fresh_show (empty : ∀ p, R.Installed p → s.prior p = fun _ => none) :
    (verifier s R <$> T =ᵈ coinSimulated s R) ∧
    Pr{let z ← T}[Y z] = a ∧
    Pr{let z ← T}[Y z ∧ G z] = a * Replay.HonestRun.onePass^3 ∧
    completeRuns T (fun z => counter z.2) = 4 * a := by
  obtain ⟨mass,cost,_⟩ := from_empty s R i cov empty
  exact ⟨(projected s R i).trans (coin_fresh s R i cov empty),
    R.sampled_replay_exact I cov,mass,cost⟩

end DeviceBinding.SharpDate.Keyed.Live
