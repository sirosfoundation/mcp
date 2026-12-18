-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpBridgeFourCost
import DeviceBinding.SharpBridgeStopMass

/-! Complete executions in the totalized client, including the original
on every branch. Only accepted packets contacting the prior can leave
a gap between the two bounds. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Honest.Online Privacy.Sampled Keyed OracleComp OracleSpec
open Rewinding AnswerTape Socket.FirstAccepting.RunLimit
open MeasureTheory ENNReal Session

set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

private theorem average_runs {X Y : Type} (src : ProbComp X) (f : X → Y × ℕ) :
    expRuns (f <$> src) = average src (fun x => ((f x).2 : ℝ≥0∞)) := by
  let : MeasurableSpace X := ⊤
  rw [expRuns_eq_expectedCalls,expectedCalls_eq_lintegral_counter,
    Functor.map_map,lintegral_evalDist_map_of_discrete]
  rfl

private theorem one_plus_three {X : Type} (src : ProbComp X) (event : X → Prop) :
    average src (fun x => 1 + {x | event x}.indicator (fun _ => 3) x) =
      1 + 3 * Pr{let x ← src}[event x] := by
  let : MeasurableSpace X := ⊤
  rw [Session.average,lintegral_add_left Measurable.of_discrete,
    lintegral_indicator_const MeasurableSet.of_discrete,prEvent_eq_evalDist_of_discrete]
  simp

private theorem one_initial (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    [DecidableEq Address] (prior : Honest.Table) (P : Replay.Prover) (q : ℕ)
    {z} (hz : z ∈ support (Replay.trial p d n hash prior P q)) : 1 ≤ z.2 := by
  rw [Replay.trial,support_map] at hz
  obtain ⟨u,hu,rfl⟩ := hz
  rw [Replay.full,Trace.replay,support_eq_of_evalDistEq
    (ResetPolicy.attempt_eagerTable fixedTape (posRun _ _ _) _)] at hu
  simp only [Trace.on_table,mem_support_bind_iff] at hu
  obtain ⟨F,_,c,_,hr⟩ := hu
  split at hr
  · rw [support_map] at hr
    obtain ⟨v,hv,rfl⟩ := hr
    rw [← Nat.zero_add 1,counted_run_add F _ 0 1,support_map] at hv
    obtain ⟨w,_,rfl⟩ := hv
    exact Nat.succ_pos _
  · rw [support_pure,Set.mem_singleton_iff] at hr
    subst u
    exact le_rfl

private theorem cap_interval (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    [DecidableEq Address] (prior : Honest.Table) (P : Replay.Prover) (q t : ℕ)
    {z} (hz : z ∈ support (Replay.cappedTrial p d n hash prior P q t)) :
    1 ≤ z.2 ∧ z.2 ≤ t+1 := by
  refine ⟨?_,Replay.capped_support p d n hash prior P q t hz⟩
  rw [support_eq_of_evalDistEq (Replay.capped_law p d n hash prior P q t),support_map] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  unfold keepOriginal
  split
  · exact Nat.succ_pos _
  · exact one_initial p d n hash prior P q hy

variable {Raw : Type} [DecidableEq Address] (R : Registration Raw) (r : Profile.Rules)
    (i : Inputs Raw) (dummy : Packet) (path : Profile.Lookups.ListAt)

local notation "Regs" => (fun _ : Unit => R)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "V" => strategy R r i dummy path
local notation "Read" => Profile.Lookups.read path
local notation "Whole" => Sample.Recorded.trials Draw Regs V 3 (some 3)
local notation "Hit" => Sample.Recorded.hits Draw Regs V
local notation "A" => (1 - Honest.fee)^3

theorem recorded_interval {z : ScoredTrace Raw} (hz : z ∈ support Whole) :
    1 ≤ z.2.2.2 ∧ z.2.2.2 ≤ 4 := by
  rw [Sample.Recorded.trials,Sample.Setup.joint,pure_bind,support_map] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  rw [Sample.Recorded.full,mem_support_bind_iff] at hy
  obtain ⟨k,_,hk⟩ := hy
  rw [Sample.Recorded.playAt,mem_support_bind_iff] at hk
  obtain ⟨⟨st,prior,log⟩,_,hp⟩ := hk
  rw [mem_support_bind_iff] at hp
  obtain ⟨tag,_,ht⟩ := hp
  rw [support_map] at ht
  obtain ⟨u,hu,rfl⟩ := ht
  let p := R.parameters k
  exact cap_interval p (r.range p) (Replay.nonce32 tag) r.hash prior
    (prover R r i dummy p st tag) 3 3 hu

theorem recorded_mean (q : ℕ) (bound : ∀ p, (path p).length ≤ q)
    (ok : Profile.admitted (fun _ : Unit => R) (Profile.Prefix.scope r (fun _ => none)) i) :
    let M := expRuns ((fun z => z.2.2) <$> Whole)
    1 + 3 * (A - Hit) ≤ M ∧ M ≤ 1 + 3 * A := by
  let yes := fun z : ScoredTrace Raw => Profile.Prefix.accepts r i (monitor r z)
  let hit := fun z : ScoredTrace Raw => Profile.Prefix.contact r i (monitor r z)
  have f := four_law R r i dummy path
  have a : Pr{let z ← Whole}[yes z] = A := by
    have eq := f.prEvent_eq (Profile.Prefix.accepts r i)
    rw [prEvent_map] at eq
    exact eq.trans (Profile.AfterKey.accept_mass Draw Regs Read (Profile.Lookups.tape q)
      (Profile.Lookups.prepare path) r i (Profile.Lookups.read_law path q bound) ok)
  have h : Pr{let z ← Whole}[hit z] = Hit := by
    have eq := f.prEvent_eq (Profile.Prefix.contact r i)
    rw [prEvent_map] at eq
    exact eq.trans (honest_contact R r i dummy path ok).symm
  have both : Pr{let z ← Whole}[yes z ∧ hit z] = Hit := by
    refine Eq.trans ?_ h
    apply prEvent_congr_of_support
    intro z hz
    refine and_iff_right_of_imp fun touched => ?_
    exact contact_accepts Draw Regs Read r i ok (on_path R r i dummy path hz)
      ((contact_strip r i _).mpr touched)
  have cold : Pr{let z ← Whole}[yes z ∧ ¬ hit z] = A - Hit := by
    conv_rhs => rw [← a,prEvent_eq_prEvent_and_add_prEvent_and_not Whole yes hit,
      both,ENNReal.add_sub_cancel_left (show Hit ≠ ⊤ by rw [← h]; exact prEvent_ne_top _)]
  dsimp only
  rw [average_runs,← cold,← a,← one_plus_three,← one_plus_three]
  constructor
  · apply average_mono
    intro z hz
    by_cases pass : yes z ∧ ¬ hit z
    · have eq := recorded_four R r i dummy path ok hz pass.1 pass.2
      norm_num [Set.indicator,pass,eq]
    · have ge := (recorded_interval R r i dummy path hz).1
      simp [Set.indicator,pass]
      exact_mod_cast ge
  · apply average_mono
    intro z hz
    by_cases pass : yes z
    · have le := (recorded_interval R r i dummy path hz).2
      norm_num [Set.indicator,pass]
      exact_mod_cast le
    · have off : ¬ live z.2.2.1.2.2.2.1.1 := by
        intro on
        exact pass ((release_iff Draw Regs Read r i ok (on_path R r i dummy path hz)).mp
          ((release_live R r i dummy path (some 3) hz).mpr on))
      have one := (inactive_charge R r i dummy path (some 3) hz off).1
      simp [Set.indicator,pass,one]

end DeviceBinding.SharpDate.Bridge
