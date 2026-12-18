-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeBitLaw
import DeviceBinding.SharpBridgeWitness

/-! On the admitted one-call run, the presence of saved siblings
is equivalent to a verified original with an actual returned frame.
The implication relies on the proved absence of provider wins for this
specific honest client. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


open Socket.FirstAccepting.RunLimit
variable {Raw : Type} (R : Registration Raw) (r : Profile.Rules) (i : Inputs Raw)
    (dummy : Packet) (path : Profile.Lookups.ListAt) [DecidableEq Address]
local notation "Regs" => (fun _ : Unit => R)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "V" => strategy R r i dummy path
local notation "Exp" => Sample.Recorded.reference Draw Regs V
variable (ok : Profile.admitted (fun _ : Unit => R) (Profile.Prefix.scope r (fun _ => none)) i)
variable (limit : Option ℕ)
local notation "Fee" => publicCost (wordsAt limit) r.hash
local notation "Whole" => Sample.Recorded.trials Draw Regs V 3 limit

local notation "View" => view R r i dummy path
local notation "Hit" => Sample.Recorded.hits Draw Regs V
local notation "Read" => Profile.Lookups.read path
local notation "Sim" => Profile.AfterKey.publicView Draw Regs Read r

local notation "Simple" => Sample.Setup.trial Draw Regs V 3 limit
variable (q : ℕ) (bound : ∀ params, (path params).length ≤ q)

def siblingFlag (z : ScoredTrace Raw) := z.2.2.1.2.2.2.2.isSome

private theorem from_saved (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (prior : Honest.Table) (P : Replay.Prover) {z : Replay.Saved × ℕ}
    (hz : z ∈ support (execute p d n hash prior limit P)) {s : Replay.Siblings}
    (got : z.1.2 = some s) : Replay.Native p d n hash z.1.1.1 s := by
  cases limit with
  | none => exact Replay.supported p d n hash prior P 3 hz got
  | some t =>
    rw [execute,support_eq_of_evalDistEq (Replay.capped_law p d n hash prior P 3 t),support_map] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    unfold keepOriginal at got ⊢
    split at got
    · have h : none = some s := got
      cases h
    · rename_i short
      rw [ite_eq_right short]
      exact Replay.supported p d n hash prior P 3 hy got

theorem flag_pairs {z : ScoredTrace Raw} (hz : z ∈ support Whole)
    (flag : siblingFlag z) : ¬ Sample.NoPairs z.1 V z.2.2 := by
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
  obtain ⟨s,got⟩ := Option.isSome_iff_exists.mp flag
  let params := R.parameters k
  have E := from_saved limit params (r.range params) (Replay.nonce32 tag) r.hash prior
    (prover R r i dummy params st tag) (z := u) hu (s := s) got
  rintro ⟨_,bad⟩
  exact bad ⟨s,got,E⟩

include ok in
theorem flag_pass {z : ScoredTrace Raw} (hz : z ∈ support Whole)
    (flag : siblingFlag z) : verified r (z.1,z.2.2) := by
  have first_in : first z ∈ support Exp := by
    rw [← support_eq_of_evalDistEq (first_law R r i dummy path limit),support_map]
    exact ⟨z,hz,rfl⟩
  have on : live z.2.2.1.2.2.2.1.1 := by
    by_contra off
    have none := (inactive_charge R r i dummy path limit hz off).2.1
    simp [siblingFlag,none] at flag
  have released := (release_live R r i dummy path limit hz).mpr on
  rw [monitor_original] at released
  obtain ⟨u,hu,doc⟩ := (show ∃ u ∈ support (Profile.AfterKey.runs Draw Regs Read r i),
      strip u = inspect r (first z) by
        simpa only [support_map, Set.mem_image] using in_wallet R r i dummy path ok first_in)
  apply (paired R r i dummy path first_in).1.mpr
  rw [← doc] at released ⊢
  exact (release_iff Draw Regs Read r i ok hu).mp released

include ok bound
theorem flag_frame {z : ScoredTrace Raw} (hz : z ∈ support Whole) :
    siblingFlag z ↔ verified r (z.1,z.2.2) ∧ returnedFrame r (z.1,z.2.2) := by
  constructor
  · intro flag
    have accepted := flag_pass R r i dummy path ok limit hz flag
    refine ⟨accepted,?_⟩
    by_contra miss
    have orig : (z.1,z.2.2) ∈ support Simple := by
      rw [← support_eq_of_evalDistEq (Sample.Recorded.trial_law Draw Regs V 3 limit),support_map]
      exact ⟨z,hz,rfl⟩
    have no_score : Sample.Setup.charge Draw Regs (Sample.reporterAt V 3 limit) = 0 := by
      cases limit with
      | none => exact (uncapped R r i dummy path ok q bound).2
      | some t => exact (at_cap R r i dummy path ok q bound t).2
    rw [← Sample.Setup.scores,Sample.Setup.submitted,prEvent_map,prEvent_eq_zero_iff] at no_score
    have no_win := no_score _ orig
    have history : Sample.History z.1 V 1 z.2.2 := by
      rw [Sample.Setup.trial,Sample.Setup.joint,pure_bind,support_map] at orig
      obtain ⟨y,hy,eq⟩ := orig
      have hist := Sample.logged R V 3 limit q 1 (Profile.Lookups.budgets Regs r i path
        (prover R r i dummy) q 3 bound (fun _ p _ => calls p R r i dummy) ()) y hy
      exact (Prod.mk.inj eq).1 ▸ (Prod.mk.inj eq).2 ▸ hist
    have bad : Sample.FrameMiss z.1 V z.2.2 := ⟨accepted,miss⟩
    exact (Sample.disjunction z.1 V z.2.2 history
      ((Sample.same_miss _ _ _).mp bad)).elim (flag_pairs R r i dummy path limit hz flag) no_win
  · rintro ⟨_,s,_,_,_,_,got,_⟩
    exact Option.isSome_iff_exists.mpr ⟨s,got⟩

end DeviceBinding.SharpDate.Bridge
