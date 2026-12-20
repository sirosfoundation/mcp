-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrefixReads

/-! A public signing client reads a parameter-dependent list in order
and then requests one signature. Every lookup is charged, including
repeated addresses. All replies and the table survive refusal. -/

namespace DeviceBinding.SharpDate.Honest.Online.ReadList
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {Raw : Type}
abbrev St := List FieldWord × Option Signature

def listed (a : Ask Raw) : List Address → OracleComp (Spec Raw) St
  | [] => do
    let sig ← liftM ((Spec Raw).query (.inr a))
    pure ([],sig)
  | j :: tail => do
    let w ← liftM ((Spec Raw).query (.inl (.inr j)))
    let z ← listed a tail
    pure (w :: z.1,z.2)

variable (path : Profile.Lookups.ListAt) (u : Parameters → Ask Raw)

def ask : Client Raw St := fun p => listed (u p) (path p)

local notation "C" => ask path u

private theorem append_reply {P : (Spec Raw).Domain → Prop} [DecidablePred P] {n : ℕ}
    {prog : OracleComp (Spec Raw) St} (bound : IsQueryBoundP prog P n)
    (w : FieldWord) :
    IsQueryBoundP (do let z ← prog; pure (w :: z.1,z.2)) P n :=
  isQueryBoundP_bind (n := n) (m := 0) bound (fun _ _ => by simp)

private theorem list_limits (a : Ask Raw) (js : List Address) :
    IsQueryBoundP (listed a js) (· matches .inl (.inr _)) js.length ∧
    IsQueryBoundP (listed a js) (fun t => t.isRight = true) 1 ∧
    IsQueryBoundP (listed a js) (fun _ => True) (js.length+1) := by
  induction js with
  | nil => simp [listed]
  | cons j tail ih =>
    simp only [listed,List.length_cons,isQueryBoundP_query_bind_iff]
    refine ⟨⟨by simp,fun w => ?_⟩,⟨by simp,fun w => ?_⟩,⟨by simp,fun w => ?_⟩⟩
    · simpa using append_reply ih.1 w
    · simpa using append_reply ih.2.1 w
    · simpa using append_reply ih.2.2 w

theorem limits (p : Parameters) :
    IsQueryBoundP (C p) (· matches .inl (.inr _)) (path p).length ∧
    IsQueryBoundP (C p) (fun t => t.isRight = true) 1 ∧
    IsQueryBoundP (C p) (fun _ => True) ((path p).length+1) :=
  list_limits (u p) (path p)

variable [DecidableEq Address] (p : Parameters) (x : BLSScalar) (policy : Policy Raw)

theorem listed_law (a : Ask Raw) (js : List Address) (σ : Table) :
    (simulateQ (phase p x policy) (listed a js)).run (σ,[]) = (do
      let (ws,cache) ← Profile.Lookups.go js σ
      let e ← $ᵗ BLSScalar
      pure ((ws,reply p x policy (a,e)),cache,[(a,e)])) := by
  induction js generalizing σ with
  | nil =>
    simp only [listed,Profile.Lookups.go,simulateQ_bind,simulateQ_spec_query,simulateQ_pure,
      phase,publicStep,StateT.run,bind_assoc,pure_bind]
    rfl
  | cons j tail ih =>
    have step : ((phase p x policy) (.inl (.inr j))).run (σ,[]) =
        (do let z ← (roStep j).run σ; pure (z.1,z.2,[])) := rfl
    simp only [listed,Profile.Lookups.go,simulateQ_bind,simulateQ_spec_query,simulateQ_pure,
      StateT.run_bind,StateT.run_pure,step,bind_assoc,pure_bind]
    refine bind_congr ?_
    rintro ⟨w,τ⟩
    rw [ih τ]
    simp only [bind_assoc,pure_bind]

theorem attempts_law :
    attempts p x policy C = (do
      let (ws,cache) ← Profile.Lookups.go (path p) (fun _ => none)
      let e ← $ᵗ BLSScalar
      pure ((ws,reply p x policy (u p,e)),cache,[(u p,e)])) :=
  listed_law p x policy (u p) (path p) _

theorem start_law :
    start p x policy C = (do
      let (ws,cache) ← Profile.Lookups.go (path p) (fun _ => none)
      let e ← $ᵗ BLSScalar
      let a := issue p x policy (u p).2 (u p).1 e
      pure ((ws,a.map Entry.reply),cache,a.toList)) := by
  rw [start,attempts_law,map_bind]
  refine bind_congr ?_
  rintro ⟨ws,cache⟩
  rw [map_bind]
  refine bind_congr fun e => ?_
  cases h : issue p x policy (u p).2 (u p).1 e <;> simp [reply,successful,entry,h]

theorem sampled_law (R : Registration Raw) :
    R.beginRun C = (do
      let k ← keys
      let q := R.parameters k
      let (ws,cache) ← Profile.Lookups.go (path q) (fun _ => none)
      let e ← $ᵗ BLSScalar
      let a := issue q k (R.policy q) (u q).2 (u q).1 e
      pure (k,(ws,a.map Entry.reply),cache,a.toList)) := by
  simp only [Registration.beginRun,start_law,map_bind,map_pure]

end DeviceBinding.SharpDate.Honest.Online.ReadList
