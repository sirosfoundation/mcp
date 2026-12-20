-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpBridgeMonitor
import DeviceBinding.SharpBridgeInactive

/-! A refused signature and a wallet stop both induce one scored
execution and no siblings. The wallet counter is zero on both stops.
All live packets retain the complete charged count. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Honest.Online Privacy.Sampled Keyed OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {Raw : Type} [DecidableEq Address] (R : Registration Raw) (r : Profile.Rules)
    (i : Inputs Raw) (dummy : Packet) (path : Profile.Lookups.ListAt) (limit : Option ℕ)
local notation "V" => strategy R r i dummy path
local notation "Whole" => Sample.Recorded.trials (pure ()) (fun _ : Unit => R) V 3 limit

private theorem no_reply (p : Parameters) (prior : Honest.Table) (st : Profile.Lookups.State)
    (tag : Replay.Nonce32) {o}
    (ho : o ∈ support (Replay.original p (r.range p) (Replay.nonce32 tag) r.hash prior
      (prover R r i dummy p st tag))) (h : st.2 = none) : ¬ live o.1 := by
  simp only [prover,h,Replay.original,Decoration.original,simulateQ_pure,StateT.run_pure,
    pure_bind,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at ho
  obtain ⟨_,_,eq⟩ := ho
  simp [eq]

private theorem branches {z : ScoredTrace Raw} (hz : z ∈ support Whole) :
    (z.2.1.1.2 = none → ¬ live z.2.2.1.2.2.2.1.1) ∧
    (¬ live z.2.2.1.2.2.2.1.1 → z.2.2.2 = 1 ∧ z.2.2.1.2.2.2.2 = none) := by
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
  let P := prover R r i dummy p st tag
  let n := Replay.nonce32 tag
  constructor
  · have orig : u.1.1 ∈ support (Replay.original p (r.range p) n r.hash prior P) := by
      have bound := calls p R r i dummy st tag
      cases limit with
      | none =>
        have law := Replay.original_law p (r.range p) n r.hash prior P 3 bound
        rw [← support_eq_of_evalDistEq law,support_map]
        exact ⟨u,hu,rfl⟩
      | some t =>
        have law := Replay.capped_original p (r.range p) n r.hash prior P 3 t bound
        rw [← support_eq_of_evalDistEq law,support_map]
        exact ⟨u,hu,rfl⟩
    exact no_reply R r i dummy p prior st tag orig
  · cases limit with
    | none => exact inactive_run p (r.range p) n r.hash prior P 3 hu
    | some t => exact inactive_capped p (r.range p) n r.hash prior P 3 t hu

theorem inactive_charge {z : ScoredTrace Raw} (hz : z ∈ support Whole)
    (off : ¬ live z.2.2.1.2.2.2.1.1) :
    z.2.2.2 = 1 ∧ z.2.2.1.2.2.2.2 = none ∧
      (monitor r z).2.2.2.1.2.2.1 = none ∧ (monitor r z).2.2.2.1.2.2.2 = 0 := by
  obtain ⟨count,missing⟩ := (branches R r i dummy path limit hz).2 off
  refine ⟨count,missing,?_⟩
  cases h : z.2.1.1.2 <;> simp [monitor,payment,h,captureOf,off]

theorem refusal_charge {z : ScoredTrace Raw} (hz : z ∈ support Whole)
    (no : z.2.1.1.2 = none) :
    z.2.2.2 = 1 ∧ z.2.2.1.2.2.2.2 = none ∧
      (monitor r z).2.2.2.1.2.2.1 = none ∧ (monitor r z).2.2.2.1.2.2.2 = 0 :=
  inactive_charge R r i dummy path limit hz ((branches R r i dummy path limit hz).1 no)

theorem charged {z : ScoredTrace Raw} (hz : z ∈ support Whole) :
    z.2.2.2 = (monitor r z).2.2.2.1.2.2.2 + if live z.2.2.1.2.2.2.1.1 then 0 else 1 := by
  by_cases on : live z.2.2.1.2.2.2.1.1
  · have yes := (mt (branches R r i dummy path limit hz).1 (not_not.mpr on))
    obtain ⟨σ,hσ⟩ := Option.ne_none_iff_exists'.mp yes
    simp [monitor,payment,hσ,captureOf,on,Honest.save]
  · have stopped := inactive_charge R r i dummy path limit hz on
    rw [ite_eq_right on,stopped.2.2.2,stopped.1]

end DeviceBinding.SharpDate.Bridge
