-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestWarmPlay
import DeviceBinding.SharpProfilePrefix

/-! The two experiments have the same unfiltered enrollment marginal.
Keep the issuer key for scoring, the optional signing reply, the actual
earlier table, and the successful log. The earlier lookup is independent
of the issuer draw. No equality of the subsequent wallet and adversarial
presentation algorithms is used or claimed. -/

namespace DeviceBinding.SharpDate.Honest.Online.Warm
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable (b : Fixture.Basis) (hash : Digest) (m : Replay.Nonce32)
local notation "A" => Privacy.Row.cell b hash m
local notation "R" => Privacy.PairTest.registration b
local notation "I" => Privacy.PairTest.first b
local notation "C" => ask b hash m

abbrev Enrollment := BLSScalarˣ × Branch.St × Table × Log ℕ

def project (z : Profile.Prefix.Trial FieldWord ℕ) : Enrollment :=
  let log := z.2.2.2.2
  (z.2.2.1,log.head?.map Entry.reply,z.1.2,log)

variable [DecidableEq Address]
local notation "Z" => Registration.beginRun (R) C
local notation "T" => Privacy.Row.initial b hash m
local notation "S" => Profile.Prefix.scope (rules hash)
local notation "pre" => StateT.run (roStep A) (fun _ => none)
local notation "X" => Profile.Prefix.runs (pure ()) (fun _ => R) (rules hash) I pre

theorem at_issuer (k : BLSScalarˣ) (prior : Table) :
    let p := (R).parameters k
    let l := (R).policy p
    let holder := Privacy.Sampled.plan (S prior) I
    (fun z => (k,z.2.head?.map Entry.reply,prior,z.2)) <$>
        challenge p k l ((R).replayHolder holder) =ᵈ (do
      let e ← $ᵗ BLSScalar
      let a := issue p k l 1 b.g e
      pure (k,a.map Entry.reply,prior,a.toList)) := by
  let p := (R).parameters k
  let l := (R).policy p
  let plan := Privacy.Sampled.plan (S prior) I
  let get := fun z : Monitored ℕ => (k,z.1.log.head?.map Entry.reply,prior,z.1.log)
  have he := congrArg (fun z => get <$> z) ((R).replay_at plan k)
  rw [Functor.map_map] at he
  change (fun u => get (attachReplay u)) <$> challenge p k l ((R).replayHolder plan) =ᵈ _
  rw [he]
  simp only [Registration.monitoredAt,monitored,scored,Functor.map_map,map_bind]
  apply EvalDistEq.bind_right
  intro e
  have E : issue p k l (plan.raw p) (plan.point p) e = issue p k l 1 b.g e := rfl
  rw [E]
  cases hs : issue p k l 1 b.g e with
  | none => rw [map_pure]; exact EvalDistEq.rfl
  | some a =>
    simp only [map_bind,Functor.map_map]
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_const (plan.nonce p) _)
    apply EvalDistEq.bind_right
    intro n
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_const (draws (plan.range p)) _)
    apply EvalDistEq.bind_right
    intro r
    exact EvalDistEq.map_const (capture p (plan.range p) n plan.hash (R).cyclic
      (credential (plan.holder p) a.input a.reply) r (plan.prior p)) (k,some a.reply,prior,[a])

theorem prefix_marginal : project <$> X =ᵈ Z := by
  rw [Profile.Prefix.runs, Profile.Prefix.afterRead, fresh, sampled_law]
  simp only [map_bind,bind_assoc,pure_bind,Profile.live,Keyed.Sample.Setup.joint,
    Functor.map_map,Registration.sampled]
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  apply EvalDistEq.bind_right
  intro k
  apply EvalDistEq.bind_right
  intro word
  exact at_issuer b hash k (T word)

end DeviceBinding.SharpDate.Honest.Online.Warm
