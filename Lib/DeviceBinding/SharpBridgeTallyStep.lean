-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpBridgeWords
import DeviceBinding.SharpReplayReturnBit
import DeviceBinding.SharpHonestOccupied

/-! The Boolean indicating return of all three siblings can only be set
on three fresh queries with enough room for four complete executions.
Its sampler still consumes the original three verifier replies. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Replay.HonestRun
open Socket.FirstAccepting.RunLimit (keepOriginal)

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

def bitAt (limit : Option ℕ) (old : Fin 3 → Option FieldWord) (a : Replay.Words) :
    ProbComp Bool :=
  if (∀ i, old i = none) ∧ 3 ≤ limit.getD 3 then returnBit a else pure false

def tallyAt (limit : Option ℕ) (old : Fin 3 → Option FieldWord) (o : Replay.Decor) :
    ProbComp (Replay.Decor × ℕ × Bool) := do
  let extra ← $ᵗ Replay.Words
  let bit ← bitAt limit old o.2
  pure (o,wordsAt limit old extra,bit)

theorem tally_fresh (limit : Option ℕ) (old : Fin 3 → Option FieldWord)
    (fresh : ∀ i, old i = none) (budget : 3 ≤ limit.getD 3) (o : Replay.Decor) :
    tallyAt limit old o =ᵈ (do let b ← returnBit o.2; pure (o,4,b)) := by
  have clear : ¬ (Pad.occupied old).Nonempty := by
    rintro ⟨i,hi⟩
    simp [Pad.occupied,fresh] at hi
  have four (ex : Replay.Words) : fullCost old ex = 4 := by
    rw [fullCost,capCost_fresh old fresh,ite_eq_right (by decide),longCount,dite_eq_right clear]
  have count (ex : Replay.Words) : wordsAt limit old ex = 4 := by
    cases limit with
    | none => exact four ex
    | some t =>
      change 3 ≤ t at budget
      change min (fullCost old ex) (t+1) = 4
      rw [four,min_eq_left (by omega)]
  simp only [tallyAt,bitAt,count,ite_eq_left (And.intro fresh budget)]
  exact OracleComp.EvalDistEq.bind_const _ _

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) (r : Honest.Draw d) [DecidableEq Address] (prior : Honest.Table)
    (x : BLSScalar) (ready : Eligible p d w r.t r.rho x) (limit : Option ℕ)
local notation "Q" => Honest.queries p d n hash cyclic w r
local notation "P" => Replay.threeCalls p d n hash cyclic w r
local notation "T" => Replay.trial p d n hash prior P 3
local notation "Exe" => execute p d n hash prior limit P
local notation "Old" => prior ∘ Q

include ready

theorem sufficient_limit (fresh : ∀ i, prior (Q i) = none) (budget : 3 ≤ limit.getD 3) :
    Exe =ᵈ T := by
  cases limit with
  | none => exact EvalDistEq.rfl
  | some t =>
    change 3 ≤ t at budget
    refine (Replay.capped_law p d n hash prior P 3 t).trans ?_
    refine EvalDistEq.of_forall_prEvent_eq (fun e => ?_)
    rw [prEvent_map]
    refine prEvent_congr_of_support _ _ _ (fun z hz => ?_)
    rw [Honest.trial_fresh p d n hash cyclic w r prior fresh] at hz
    have eq := four p d n hash cyclic w r x ready hz
    rw [keepOriginal,ite_eq_right (show ¬ t+1 < z.2 by omega)]

theorem blocked_none (blocked : ¬ ((∀ i, prior (Q i) = none) ∧ 3 ≤ limit.getD 3))
    {z} (hz : z ∈ support Exe) : z.1.2 = none := by
  cases limit with
  | none =>
    obtain ⟨i,hi⟩ := not_forall.mp (fun h => blocked ⟨h,le_rfl⟩)
    exact Honest.occupied_none p d n hash cyclic w r prior i hi hz
  | some t =>
    change ¬ ((∀ i, prior (Q i) = none) ∧ 3 ≤ t) at blocked
    change z ∈ support (Replay.cappedTrial p d n hash prior P 3 t) at hz
    rw [support_eq_of_evalDistEq (Replay.capped_law p d n hash prior P 3 t),support_map] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    unfold keepOriginal
    split
    · rfl
    next short =>
      by_cases fresh : ∀ i, prior (Q i) = none
      · rw [Honest.trial_fresh p d n hash cyclic w r prior fresh] at hy
        have eq := four p d n hash cyclic w r x ready hy
        exact (blocked ⟨fresh,by omega⟩).elim
      obtain ⟨i,hi⟩ := not_forall.mp fresh
      exact Honest.occupied_none p d n hash cyclic w r prior i hi hy

theorem blocked_tally (blocked : ¬ ((∀ i, prior (Q i) = none) ∧ 3 ≤ limit.getD 3)) :
    (fun z => (z.1.1,z.2,z.1.2.isSome)) <$> Exe =ᵈ
      (Replay.original p d n hash prior P >>= tallyAt limit (Old)) := by
  have cost : (fun z => (z.1.1,z.2)) <$> Exe =ᵈ (do
      let o ← Replay.original p d n hash prior P
      let extra ← $ᵗ Replay.Words
      pure (o,wordsAt limit (Old) extra)) := by
    cases limit with
    | none => exact full_joint p d n hash cyclic w r prior x ready
    | some t => exact joint_at p d n hash cyclic w r prior x ready t
  have projected := cost.map (fun v => (v.1,v.2,false))
  simp only [map_bind,map_pure,Functor.map_map] at projected
  have off : ¬ ((∀ i, (Old) i = none) ∧ 3 ≤ limit.getD 3) := blocked
  change _ =ᵈ (Replay.original p d n hash prior P >>= fun o => tallyAt limit (Old) o)
  simp only [tallyAt,bitAt,ite_eq_right off,pure_bind]
  refine EvalDistEq.trans ?_ projected
  refine EvalDistEq.of_forall_prEvent_eq (fun e => ?_)
  rw [prEvent_map,prEvent_map]
  refine prEvent_congr_of_support _ _ _ (fun z hz => ?_)
  rw [blocked_none p d n hash cyclic w r prior x ready limit blocked hz]
  rfl

end DeviceBinding.SharpDate.Bridge
