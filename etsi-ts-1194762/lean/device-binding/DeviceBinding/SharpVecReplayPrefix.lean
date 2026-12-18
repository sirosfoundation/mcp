-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecReplayLoss
import Socket.Credential.LimitedClients

/-! A once-only pre-nonce computation. The continuation sees its
returned state and nonce. The cache is threaded by the oracle. The
private log is retained only for scoring, never sent to the reader.
The cost counts second-phase executions only. -/

namespace DeviceBinding.SharpVec.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
variable {L N D : ℕ}
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential
open MeasureTheory Rewinding

variable (p : Config L N D) (hash : Digest L N D)
  {St Log Nonce : Type} [DecidableEq (Address L N D)] [SampleableType Nonce]
  (start : ProbComp (St × Table L N D × Log)) (encode : Nonce → PluginNonce) (P : St → Nonce → Prover L N D)
  (q₂ : ℕ)

noncomputable def prefixOriginal : ProbComp (Log × Nonce × Decor L N D) := do
  let (st,σ,log) ← start
  let n ← $ᵗ Nonce
  (fun z => (log,n,z)) <$> original p (encode n) hash σ (P st n)

noncomputable def prefixTrial : ProbComp ((Log × Nonce × Saved L N D) × ℕ) := do
  let (st,σ,log) ← start
  let n ← $ᵗ Nonce
  (fun r => ((log,n,r.1),r.2)) <$> trial p (encode n) hash σ (P st n) q₂

local notation "PT" => prefixTrial p hash start encode P q₂
local notation "PO" => prefixOriginal p hash start encode P

def project (r : (Log × Nonce × Saved L N D) × ℕ) : Log × Nonce × Decor L N D :=
  (r.1.1,r.1.2.1,r.1.2.2.1)

theorem prefix_law
    (bound : ∀ st n, IsQueryBoundP (P st n) (fun t => t.isRight = true) q₂) :
    project <$> PT =ᵈ PO := by
  simp only [prefixOriginal,prefixTrial,map_bind,Functor.map_map]
  apply EvalDistEq.bind_right
  rintro ⟨st,σ,log⟩
  apply EvalDistEq.bind_right
  intro n
  have law := (original_law p (encode n) hash σ (P st n) q₂ (bound st n)).map
    (fun z => (log,n,z))
  rw [Functor.map_map] at law
  exact law

theorem prefix_supported {r} (mem : r ∈ support PT) {s} (got : r.1.2.2.2 = some s) :
    Native p (encode r.1.2.1) hash r.1.2.2.1.1 s := by
  simp only [prefixTrial,mem_support_bind_iff,support_map] at mem
  obtain ⟨⟨st,σ,log⟩,_,n,_,z,hz,rfl⟩ := mem
  exact supported p (encode n) hash σ (P st n) q₂ hz got

omit [DecidableEq (Address L N D)] [SampleableType Nonce] in
private theorem average_cost {α β : Type} (draw : ProbComp α) (next : α → ProbComp (β × ℕ))
    (c : ℝ≥0∞) (bound : ∀ a, expectedCalls (next a) ≤ c) :
    expectedCalls (draw >>= next) ≤ c := by
  let : MeasurableSpace α := ⊤
  rw [expectedCalls_bind]
  calc
    _ ≤ ∫⁻ _, c ∂𝒟[draw] := lintegral_mono bound
    _ = c * 𝒟[draw] Set.univ := lintegral_const _
    _ ≤ c := mul_le_of_le_one_right' (evalDist_apply_univ_le_one draw)

theorem prefix_cost : expRuns PT ≤ (q₂ : ℝ≥0∞) + 7 := by
  rw [expRuns_eq_expectedCalls,prefixTrial]
  refine average_cost _ _ _ fun ⟨st,σ,log⟩ => ?_
  refine average_cost _ _ _ fun n => ?_
  rw [expectedCalls_map_output (fun z => (log,n,z)), ← expRuns_eq_expectedCalls]
  exact cost p (encode n) hash σ (P st n) q₂

end DeviceBinding.SharpVec.Replay

/-! A same-original pair result with an arbitrary bounded prefix and
a uniform nonce. No cost or security claim for signing, for opening
agreement, or for nonzero factors of the validity reader. -/

namespace DeviceBinding.SharpVec.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
variable {L N D : ℕ}
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential

private theorem charge {α β : Type} (draw : ProbComp α) (next : α → ProbComp β)
    (test : β → Prop) (bad : α → Prop) (c : ℝ≥0∞)
    (small : ∀ a ∈ support draw, ¬ bad a → Pr{let z ← next a}[test z] ≤ c) :
    Pr{let z ← draw >>= next}[test z] ≤ Pr{let a ← draw}[bad a] + c := by
  let visit := fun a : α => (pure a : ProbComp α)
  have check (a : α) (ha : a ∈ support draw) :
      Pr{let z ← next a}[test z] ≤ Pr{let b ← visit a}[bad b] + c +
        Pr{let _ ← visit a}[False] := by
    by_cases h : bad a
    · exact (prEvent_le_one _).trans (by simp [visit,h])
    · simpa [visit,h] using small a ha h
  simpa [visit] using prEvent_bind_le_add3 draw next visit visit test bad (fun _ => False) c check

variable (p : Config L N D) (hash : Digest L N D)
  {St Log Nonce : Type} [DecidableEq (Address L N D)] [SampleableType Nonce]
  (start : ProbComp (St × Table L N D × Log)) (encode : Nonce → PluginNonce) (P : St → Nonce → Prover L N D)
  (q₂ : ℕ)

local notation "PT" => prefixTrial p hash start encode P q₂
local notation "PO" => prefixOriginal p hash start encode P

variable [Fintype Nonce]

theorem prefix_missing (x : BLSScalar)
    (inj : Function.Injective encode) (q₁ : ℕ)
    (size : ∀ z ∈ support start, CacheSize z.2.1 q₁)
    (bound : ∀ st n, IsQueryBoundP (P st n) (fun t => t.isRight = true) q₂) :
    Pr{let r ← PT}[
      Accepted p (encode r.1.2.1) hash x r.1.2.2.1 ∧
        ¬ Found p (encode r.1.2.1) hash r.1.2.2.1 r.1.2.2.2] ≤
      (q₁ : ℝ≥0∞) / Fintype.card Nonce + loss q₂ := by
  unfold prefixTrial
  refine prEvent_bind_le_of_support _ _ _ ?_
  rintro ⟨st,σ,log⟩ h
  refine le_trans ?_ (add_le_add (prior_fee p hash σ encode inj q₁ (size _ h)) le_rfl)
  refine charge _ _ _ _ _ ?_
  intro n _ skip
  rw [prEvent_map]
  refine le_trans ?_ (fresh_missing p (encode n) hash σ (P st n) q₂ x (bound st n))
  exact prEvent_mono _ _ _ fun r bad =>
    ⟨⟨bad.1,untouched p hash σ (encode n) skip r.1.1.1⟩,bad.2⟩

/-- A single experiment, including rejection. The original, the verifier
answers used in its keyed test and the replayed siblings are related on
that same run. The prefix is sampled just once before all replays. -/
theorem prefix_replay (x : BLSScalar)
    (inj : Function.Injective encode) (q₁ : ℕ)
    (size : ∀ z ∈ support start, CacheSize z.2.1 q₁)
    (bound : ∀ st n, IsQueryBoundP (P st n) (fun t => t.isRight = true) q₂) :
    (project <$> PT =ᵈ PO) ∧
    (∀ r ∈ support PT, ∀ s, r.1.2.2.2 = some s →
      Native p (encode r.1.2.1) hash r.1.2.2.1.1 s) ∧
    Pr{let r ← PT}[
      Accepted p (encode r.1.2.1) hash x r.1.2.2.1 ∧
        ¬ Found p (encode r.1.2.1) hash r.1.2.2.1 r.1.2.2.2] ≤
      (q₁ : ℝ≥0∞) / Fintype.card Nonce + loss q₂ ∧
    expRuns PT ≤ (q₂ : ℝ≥0∞) + 7 :=
  ⟨prefix_law p hash start encode P q₂ bound,
    fun _ h _ e => prefix_supported p hash start encode P q₂ h e,
    prefix_missing p hash start encode P q₂ x inj q₁ size bound,
    prefix_cost p hash start encode P q₂⟩

end DeviceBinding.SharpVec.Replay

/-! The exact stopped law with all original replies and the successful
pre-nonce log, followed by a single count tail before any case split. -/

namespace DeviceBinding.SharpVec.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
variable {L N D : ℕ}
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential
open Socket.FirstAccepting.RunLimit

variable (p : Config L N D) (hash : Digest L N D)
  {St Log Nonce : Type} [DecidableEq (Address L N D)] [SampleableType Nonce]
  (start : ProbComp (St × Table L N D × Log)) (encode : Nonce → PluginNonce) (P : St → Nonce → Prover L N D)
  (q₂ : ℕ)

local notation "PT" => prefixTrial p hash start encode P q₂
local notation "PO" => prefixOriginal p hash start encode P

variable (t : ℕ)

noncomputable def cappedPrefix : ProbComp ((Log × Nonce × Saved L N D) × ℕ) := do
  let (st,σ,log) ← start
  let n ← $ᵗ Nonce
  (fun r => ((log,n,r.1),r.2)) <$> cappedTrial p (encode n) hash σ (P st n) q₂ t

def trim (t : ℕ) (r : (Log × Nonce × Saved L N D) × ℕ) : (Log × Nonce × Saved L N D) × ℕ :=
  if t+1 < r.2 then ((r.1.1,r.1.2.1,r.1.2.2.1,none),t+1) else r

local notation "PC" => cappedPrefix p hash start encode P q₂ t

theorem clip_law : PC =ᵈ trim t <$> PT := by
  simp only [cappedPrefix,prefixTrial,map_bind]
  apply EvalDistEq.bind_right
  rintro ⟨st,σ,log⟩
  apply EvalDistEq.bind_right
  intro n
  let put (r : Saved L N D × ℕ) := ((log,n,r.1),r.2)
  have eq : (fun r => put (keepOriginal (t+1) r)) = fun r => trim t (put r) := by
    funext z
    by_cases h : t+1 < z.2
    · simp [put,keepOriginal,trim,h]
    · simp [put,keepOriginal,trim,h]
  have law := (capped_law p (encode n) hash σ (P st n) q₂ t).map put
  rw [Functor.map_map, eq] at law
  rw [Functor.map_map]
  exact law

theorem capped_prefix_law
    (bound : ∀ st n, IsQueryBoundP (P st n) (fun t => t.isRight = true) q₂) :
    project <$> PC =ᵈ PO := by
  have law := (clip_law p hash start encode P q₂ t).map project
  have eq : (fun r : (Log × Nonce × Saved L N D) × ℕ => project (trim t r)) = project := by
    funext z
    unfold trim
    split <;> rfl
  rw [Functor.map_map,eq] at law
  exact law.trans (prefix_law p hash start encode P q₂ bound)

theorem capped_prefix_support {r} (mem : r ∈ support PC) :
    r.2 ≤ t+1 ∧ (∀ s, r.1.2.2.2 = some s → Native p (encode r.1.2.1) hash r.1.2.2.1.1 s) := by
  rw [support_eq_of_evalDistEq (clip_law p hash start encode P q₂ t),support_map] at mem
  obtain ⟨z,hz,rfl⟩ := mem
  unfold trim
  split
  · exact ⟨le_rfl,fun _ e => nomatch e⟩
  · exact ⟨Nat.le_of_not_gt (by assumption),fun _ h =>
      prefix_supported p hash start encode P q₂ hz h⟩

noncomputable def tail (q₂ t : ℕ) : ℝ≥0∞ :=
  ((q₂ : ℝ≥0∞) + 7) / ((t+1 : ℕ) : ℝ≥0∞)

/-- One tail for an arbitrary event of the entire retained output. -/
theorem clipped_event (event : (Log × Nonce × Saved L N D) × ℕ → Prop) :
    Pr{let z ← PC}[event z] ≤ Pr{let z ← PT}[event z] + tail q₂ t := by
  have over := (Pair.count_tail PT (t+1) (Nat.succ_pos t)).trans
    (ENNReal.div_le_div_right (prefix_cost p hash start encode P q₂) _)
  rw [(clip_law p hash start encode P q₂ t).prEvent_eq,prEvent_map]
  refine le_trans ?_ ((prEvent_or_le _ _ _).trans (add_le_add le_rfl over))
  apply prEvent_mono
  intro r h
  by_cases off : t+1 < r.2
  · exact .inr off
  · exact .inl (by simpa only [trim,ite_eq_right off] using h)


/-- The actual limited program keeps the entire unfiltered original.
Only one count tail is charged for all three searches together. -/
theorem prefix_capped [Fintype Nonce] (x : BLSScalar)
    (inj : Function.Injective encode) (q₁ : ℕ)
    (size : ∀ z ∈ support start, CacheSize z.2.1 q₁)
    (bound : ∀ st n, IsQueryBoundP (P st n) (fun u => u.isRight = true) q₂) :
    (project <$> PC =ᵈ PO) ∧
    (∀ r ∈ support PC, r.2 ≤ t+1 ∧ ∀ s, r.1.2.2.2 = some s →
      Native p (encode r.1.2.1) hash r.1.2.2.1.1 s) ∧
    Pr{let r ← PC}[
      Accepted p (encode r.1.2.1) hash x r.1.2.2.1 ∧
        ¬ Found p (encode r.1.2.1) hash r.1.2.2.1 r.1.2.2.2] ≤
      (q₁ : ℝ≥0∞) / Fintype.card Nonce + loss q₂ + tail q₂ t :=
  ⟨capped_prefix_law p hash start encode P q₂ t bound,
    fun _ h => capped_prefix_support p hash start encode P q₂ t h,
    (clipped_event p hash start encode P q₂ t _).trans (add_le_add
      (prefix_missing p hash start encode P q₂ x inj q₁ size bound) le_rfl)⟩

end DeviceBinding.SharpVec.Replay
