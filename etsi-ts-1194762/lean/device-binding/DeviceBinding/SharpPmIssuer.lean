-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpVecBounds

/-! Reuse the keyed signer, policy and successful-ledger filter at any
address type. The issuer sees each call even if it is refused. -/

namespace DeviceBinding.SharpVec.Tagged
open AcceptedTranscript AcceptedTranscript.G2 Star Socket Honest Honest.Online
open OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

abbrev Program (H Raw : Type) (L : ℕ) := (unifSpec + (H →ₒ FieldWord)) + Send L Raw
abbrev Wallet (H : Type) (L N D : ℕ) (Raw St : Type) :=
  Config L N D → OracleComp (Program H Raw L) St
abbrev State (H : Type) := Cache H FieldWord

variable {L N D : ℕ} {Raw St H : Type} (p : Config L N D) (x : BLSScalar) (policy : Policy L Raw)
    [DecidableEq H]

def phase : QueryImpl (Program H Raw L) (StateT (State H × Ledger L Raw) ProbComp) :=
  fun i => match i with
    | .inl t => fun ⟨σ,calls⟩ => do
        let z ← (roImpl t).run σ
        pure (z.1,z.2,calls)
    | .inr a => fun ⟨σ,calls⟩ => do
        let z ← publicStep p x policy a calls
        pure (z.1,σ,z.2)

variable (client : Wallet H L N D Raw St)

def attempts : ProbComp (St × State H × Ledger L Raw) :=
  (simulateQ (phase p x policy) (client p)).run ((fun _ => none),[])

def start : ProbComp (St × State H × Log L Raw) :=
  (fun z => (z.1,z.2.1,successful p x policy z.2.2)) <$> attempts p x policy client

theorem start_logged {z : St × State H × Log L Raw}
    (hz : z ∈ support (start p x policy client)) :
    ∀ a ∈ z.2.2, Logged p x policy a.raw a.input.1 a := by
  rw [start,support_map] at hz
  obtain ⟨_,_,rfl⟩ := hz
  exact fun a ha => (logged p x policy ha).1

theorem phase_size (P : OracleComp (Program H Raw L) St) (q : ℕ)
    (bound : IsQueryBoundP P (· matches .inl (.inr _)) q)
    (σ : State H) (calls : Ledger L Raw) (n : ℕ) (size : CacheSize σ n)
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

theorem phase_calls (P : OracleComp (Program H Raw L) St) (s : ℕ)
    (bound : IsQueryBoundP P (fun t => t.isRight = true) s)
    (σ : State H) (calls : Ledger L Raw)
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

variable (client : Wallet H L N D Raw St)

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


end DeviceBinding.SharpVec.Tagged
