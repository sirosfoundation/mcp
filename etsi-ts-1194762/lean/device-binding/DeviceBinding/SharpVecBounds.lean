-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecOnline

/-! The two budgets count roStep calls and all signing attempts,
respectively. An unsuccessful private draw consumes a call. Duplicated
successes keep their order and multiplicity. -/

namespace DeviceBinding.SharpVec.Honest.Online
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open OracleComp OracleSpec

variable {L N D : ℕ} {Raw St : Type} (p : Config L N D) (x : BLSScalar) (policy : Policy L Raw)

variable [DecidableEq (Address L N D)]

theorem phase_size (P : OracleComp (Spec L N D Raw) St) (q : ℕ)
    (bound : IsQueryBoundP P (· matches .inl (.inr _)) q)
    (σ : Table L N D) (calls : Ledger L Raw) (n : ℕ) (size : CacheSize σ n)
    {z} (hz : z ∈ support ((simulateQ (phase p x policy) P).run (σ,calls))) :
    CacheSize z.2.1 (n+q) := by
  induction P using OracleComp.inductionOn generalizing q σ calls n with
  | pure _ =>
    simp only [simulateQ_pure,StateT.run_pure,support_pure,Set.mem_singleton_iff] at hz
    subst z
    obtain ⟨l,len,covered⟩ := size
    exact ⟨l,by omega,covered⟩
  | query_bind t f ih =>
    rw [isQueryBoundP_query_bind_iff] at bound
    rw [simulateQ_bind,simulateQ_spec_query,StateT.run_bind,mem_support_bind_iff] at hz
    obtain ⟨out,ho,hz⟩ := hz
    rcases t with (i | j) | a
    · simp only [phase,StateT.run,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at ho
      obtain ⟨v,hv,rfl⟩ := ho
      have eq := roImpl_coin_support i σ v hv
      exact ih v.1 q (by simpa using bound.2 v.1) v.2 calls n (eq ▸ size) hz
    · simp only [phase,StateT.run,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at ho
      obtain ⟨v,hv,rfl⟩ := ho
      have pos : 0 < q := by simpa using bound.1
      obtain ⟨l,len,covered⟩ := size
      have bigger : CacheSize v.2 (n+1) :=
        ⟨j :: l,by simp; omega,fun k h =>
          (roStep_support j σ v hv k h).elim
            (fun he => he ▸ List.mem_cons_self)
            (fun hk => List.mem_cons_of_mem _ (covered k hk))⟩
      have next := ih v.1 (q-1) (by simpa using bound.2 v.1) v.2 calls (n+1) bigger hz
      rwa [show n + 1 + (q - 1) = n + q by omega] at next
    · simp only [phase,StateT.run,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at ho
      obtain ⟨v,_,rfl⟩ := ho
      exact ih v.1 q (by simpa using bound.2 v.1) σ v.2 n size hz

theorem phase_calls (P : OracleComp (Spec L N D Raw) St) (s : ℕ)
    (bound : IsQueryBoundP P (fun t => t.isRight = true) s)
    (σ : Table L N D) (calls : Ledger L Raw)
    {z} (hz : z ∈ support ((simulateQ (phase p x policy) P).run (σ,calls))) :
    ∃ tail, z.2.2 = calls ++ tail ∧ tail.length ≤ s := by
  induction P using OracleComp.inductionOn generalizing s σ calls with
  | pure _ =>
    simp only [simulateQ_pure,StateT.run_pure,support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact ⟨[],by simp⟩
  | query_bind t f ih =>
    rw [isQueryBoundP_query_bind_iff] at bound
    rw [simulateQ_bind,simulateQ_spec_query,StateT.run_bind,mem_support_bind_iff] at hz
    obtain ⟨out,ho,hz⟩ := hz
    rcases t with t | a
    · simp only [phase,StateT.run,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at ho
      obtain ⟨v,_,rfl⟩ := ho
      exact ih v.1 s (by simpa using bound.2 v.1) v.2 calls hz
    · simp only [phase,publicStep,StateT.run,mem_support_bind_iff,support_pure,
        Set.mem_singleton_iff] at ho
      obtain ⟨_,⟨e,_,rfl⟩,rfl⟩ := ho
      have pos : 0 < s := by simpa using bound.1
      obtain ⟨tail,eq,len⟩ := ih (reply p x policy (a,e)) (s-1)
        (by simpa using bound.2 (reply p x policy (a,e))) σ (calls ++ [(a,e)]) hz
      exact ⟨(a,e) :: tail, by simpa only [List.append_assoc,List.singleton_append] using eq,
        by simp; omega⟩

variable (client : Client L N D Raw St)

theorem start_size (q₁ : ℕ)
    (hq : IsQueryBoundP (client p) (· matches .inl (.inr _)) q₁)
    {z} (hz : z ∈ support (start p x policy client)) :
    CacheSize z.2.1 q₁ := by
  rw [start,support_map] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  simpa only [zero_add] using
    phase_size p x policy (client p) q₁ hq (fun _ => none) [] 0 ⟨[],by simp⟩ hy

theorem start_calls (s : ℕ)
    (hs : IsQueryBoundP (client p) (fun t => t.isRight = true) s)
    {z} (hz : z ∈ support (start p x policy client)) :
    z.2.2.length ≤ s ∧
    ∃ calls, (z.1,z.2.1,calls) ∈ support (attempts p x policy client) ∧
      calls.length ≤ s ∧ z.2.2 = successful p x policy calls := by
  rw [start,support_map] at hz
  obtain ⟨⟨st,σ,calls⟩,hy,rfl⟩ := hz
  have bound : calls.length ≤ s := by
    obtain ⟨tail,eq,len⟩ := phase_calls p x policy (client p) s hs (fun _ => none) [] hy
    change calls = [] ++ tail at eq
    rw [eq,List.nil_append]
    exact len
  exact ⟨(List.length_filterMap_le (entry p x policy) calls).trans bound,calls,hy,bound,rfl⟩

end DeviceBinding.SharpVec.Honest.Online
