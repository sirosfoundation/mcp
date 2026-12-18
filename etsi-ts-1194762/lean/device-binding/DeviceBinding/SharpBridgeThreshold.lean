-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpBridgeTrial

/-! A returned triple costs at least four complete executions in this
particular first-accepting algorithm. One execution supplies the original
and each successful round has made at least one counted call. No fresh
cache or admission hypothesis enters this lower bound. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec Rewinding
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
open Honest.Online Privacy.Sampled Keyed Socket.FirstAccepting.RunLimit

private theorem round_floor {P m : ℕ} {A : Type}
    (F : (Fin P → FieldWord) → A) (idx : Fin m → A → Option (Fin P))
    (ver : Fin m → A → FieldWord → Bool) (c : Fin P → FieldWord) (b : A)
    (i : Fin m) (s : ℕ) {z : Option (FieldWord × A) × ℕ}
    (hz : z ∈ support ((simulateQ (coins (S := ℕ) + counted F)
      (roundAt idx ver c b i)).run s)) (ok : z.1 ≠ none) : s < z.2 := by
  unfold roundAt at hz
  cases h : idx i b with
  | none =>
    simp [h] at hz
    subst z
    exact (ok rfl).elim
  | some j =>
    simp only [h,poolRound_counted,support_map] at hz
    obtain ⟨ds,_,rfl⟩ := hz
    cases ds with
    | nil => exact (ok rfl).elim
    | cons _ _ => exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

private theorem all_floor {Q A B : Type} (F : Q → A) {m : ℕ}
    (rounds : Fin m → OracleComp (unifSpec + rerunSpec Q A) (Option B))
    (paid : ∀ i s, ∀ z ∈ support ((simulateQ (coins (S := ℕ) + counted F)
        (rounds i)).run s), z.1 ≠ none → s < z.2)
    (s : ℕ) {z} (hz : z ∈ support ((simulateQ (coins (S := ℕ) + counted F)
      (untilFail rounds)).run s)) (ok : z.1 ≠ none) : s + m ≤ z.2 := by
  induction m generalizing s with
  | zero =>
    simp [untilFail] at hz
    subst z
    exact le_rfl
  | succ m ih =>
    rw [run_untilFail_succ,mem_support_bind_iff] at hz
    obtain ⟨⟨_ | a,k⟩,head,tail⟩ := hz
    · simp only [support_pure,Set.mem_singleton_iff] at tail
      exact (ok (congrArg Prod.fst tail)).elim
    · have h₀ : s < k := paid 0 s _ head (by simp)
      simp only [support_map] at tail
      obtain ⟨y,hy,rfl⟩ := tail
      have hy' : y.1 ≠ none := by
        intro e
        apply ok
        simp [e]
      have h₁ := ih (fun i => rounds i.succ) (fun i => paid i.succ) k hy hy'
      change s + (m+1) ≤ y.2
      omega

variable [DecidableEq Address]

theorem sibling_floor (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (prior : Honest.Table) (P : Replay.Prover) (q : ℕ) {z}
    (hz : z ∈ support (Replay.trial p d n hash prior P q))
    (got : z.1.2 ≠ none) : 4 ≤ z.2 := by
  rw [Replay.trial,support_map] at hz
  obtain ⟨u,hu,rfl⟩ := hz
  rw [Replay.full,Trace.replay,support_eq_of_evalDistEq
    (ResetPolicy.attempt_eagerTable fixedTape (posRun _ _ _) _)] at hu
  simp only [Trace.on_table,mem_support_bind_iff] at hu
  obtain ⟨F,_,c,_,hr⟩ := hu
  split at hr
  · rw [support_map] at hr
    obtain ⟨y,hy,rfl⟩ := hr
    refine all_floor F _ (fun j s _ hs => round_floor F _ _ c (F c) j s hs) 1 hy ?_
    intro no
    apply got
    simp [Replay.keep,no]
  · rw [support_pure,Set.mem_singleton_iff] at hr
    subst u
    exact (got rfl).elim

theorem short_capped (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (prior : Honest.Table) (P : Replay.Prover) (q t : ℕ) (ht : t < 3) {z}
    (hz : z ∈ support (Replay.cappedTrial p d n hash prior P q t)) : z.1.2 = none := by
  rw [support_eq_of_evalDistEq (Replay.capped_law p d n hash prior P q t),support_map] at hz
  obtain ⟨u,hu,rfl⟩ := hz
  by_cases over : t+1 < u.2
  · rw [keepOriginal,ite_eq_left over]
  · rw [keepOriginal,ite_eq_right over]
    by_contra got
    have := sibling_floor p d n hash prior P q hu got
    omega

variable {Raw : Type} (R : Registration Raw) (r : Profile.Rules) (i : Inputs Raw)
    (dummy : Packet) (path : Profile.Lookups.ListAt) (t : ℕ) (ht : t < 3)
include ht
local notation "Regs" => (fun _ : Unit => R)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "V" => strategy R r i dummy path
local notation "Whole" => Sample.Recorded.trials Draw Regs V 3 (some t)
local notation "Simple" => Sample.Setup.trial Draw Regs V 3 (some t)

theorem no_short_return {z : ScoredTrace Raw} (hz : z ∈ support Whole) :
    z.2.2.1.2.2.2.2 = none := by
  rw [Sample.Recorded.trials,Sample.Setup.joint,pure_bind,support_map] at hz
  obtain ⟨u,hu,rfl⟩ := hz
  rw [Sample.Recorded.full,mem_support_bind_iff] at hu
  obtain ⟨k,_,hu⟩ := hu
  rw [Sample.Recorded.playAt,mem_support_bind_iff] at hu
  obtain ⟨⟨st,prior,log⟩,_,hn⟩ := hu
  rw [mem_support_bind_iff] at hn
  obtain ⟨n,_,ho⟩ := hn
  rw [support_map] at ho
  obtain ⟨y,hy,rfl⟩ := ho
  exact short_capped _ _ _ _ _ _ 3 t ht hy

theorem short_frame_zero :
    Pr{let z ← Simple}[
      let k := z.2.1.1
      let p := z.1.parameters k
      let n := Replay.nonce32 z.2.1.2.2.1
      let saved := z.2.1.2.2.2
      Replay.Accepted p (r.range p) n r.hash k saved.1 ∧
        Framed p (r.range p) n r.hash k (z.1.policy p) z.2.1.2.1 saved] = 0 := by
  rw [← (Sample.Recorded.trial_law Draw Regs V 3 (some t)).prEvent_eq,prEvent_map,
      prEvent_eq_zero_iff]
  rintro z hz ⟨_,s,_,_,_,_,ret,_⟩
  have off := (no_short_return R r i dummy path t ht hz).symm.trans ret
  exact Option.some_ne_none s off.symm

end DeviceBinding.SharpDate.Bridge
